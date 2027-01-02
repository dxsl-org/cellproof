// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Automated Specification Inference & Contract Mining (`cellproof infer-spec`).
//!
//! Bootstraps human-reviewable `.spec.toml` drafts (single-function or multi-function
//! `[[functions]]`) from existing Rust, Zig, C, C++, Python (Monty), and TypeScript (`ts_pure`)
//! source files by combining `source_qfbv` AST extraction, `cellproof-qfbv-cdcl` safety/invariant
//! synthesis, `WeakSpec` mutation sanity checks, and `explain-spec` witness generation.
//!
//! Security boundary: AI agents are blocked by Spec-Guard from writing directly into
//! `.agents/specs/**`; humans review the inferred draft + concrete witnesses and lock it via
//! `cellproof lock-spec --sign`.

use std::collections::BTreeMap;
use std::path::Path;

use cellproof_core::vacuity_ast::{type_bounds, ContractSpec};
use serde::{Deserialize, Serialize};

use crate::adapters::{AdapterStatus, VerifyRequestContext};
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::runner::{CommandRunner, RunnerLimits};
use crate::source_qfbv::{inspect_source_functions, verify_source_function_qfbv, SourceFnSummary};
use crate::vacuity_smt::{check_non_vacuous_smt, explain_spec_witnesses};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct InferredFunctionSpec {
    pub function: String,
    pub ordered_params: Vec<(String, String)>,
    pub return_type: String,
    pub requires: String,
    pub ensures: String,
    pub verified_v2: bool,
    pub weak_spec_status: String,
    pub witnesses: Vec<BTreeMap<String, String>>,
    pub notes: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct InferSpecReport {
    pub ok: bool,
    pub target_name: String,
    pub language: String,
    pub entry_path: String,
    pub functions: Vec<InferredFunctionSpec>,
    pub rendered_spec_toml: String,
}

fn infer_language_from_ext(path: &Path) -> Option<&'static str> {
    match path
        .extension()
        .and_then(|e| e.to_str())
        .map(str::to_ascii_lowercase)
        .as_deref()
    {
        Some("rs") => Some("rust"),
        Some("zig") => Some("zig"),
        Some("c" | "h") => Some("c"),
        Some("cpp" | "cc" | "cxx" | "hpp") => Some("cpp"),
        Some("py") => Some("python"),
        Some("ts" | "mts") => Some("typescript"),
        _ => None,
    }
}

fn is_unsigned_type(ty: &str) -> bool {
    matches!(
        ty.trim().to_ascii_lowercase().as_str(),
        "u8" | "u16" | "u32" | "u64" | "usize" | "nat"
    )
}

fn is_bool_type(ty: &str) -> bool {
    matches!(ty.trim().to_ascii_lowercase().as_str(), "bool" | "boolean")
}

fn build_bound_clauses(
    params: &[(String, String)],
    upper: i64,
    non_neg_signed: bool,
    nonzero_last: bool,
) -> String {
    let mut clauses = Vec::new();
    for (idx, (name, ty)) in params.iter().enumerate() {
        if is_bool_type(ty) {
            continue;
        }
        let max_v = type_bounds(&ty.to_ascii_lowercase())
            .map(|(_, hi)| hi.min(i128::from(upper)))
            .unwrap_or(i128::from(upper));
        let is_nz = nonzero_last && idx + 1 == params.len();
        if is_unsigned_type(ty) || non_neg_signed {
            if is_nz {
                clauses.push(format!("{name} >= 1 && {name} <= {max_v}"));
            } else if is_unsigned_type(ty) {
                clauses.push(format!("{name} <= {max_v}"));
            } else {
                clauses.push(format!("{name} >= 0 && {name} <= {max_v}"));
            }
        } else if is_nz {
            clauses.push(format!("{name} >= 1 && {name} <= {max_v}"));
        } else {
            let min_v = -max_v;
            clauses.push(format!("{name} >= {min_v} && {name} <= {max_v}"));
        }
    }
    if clauses.is_empty() {
        String::from("true")
    } else {
        clauses.join(" && ")
    }
}

struct InferCtx<'a> {
    runner: &'a dyn CommandRunner,
    entry: &'a Path,
    src_text: &'a str,
    lang: &'a str,
    limits: &'a RunnerLimits,
}

fn test_contract_qfbv(
    ic: &InferCtx<'_>,
    summary: &SourceFnSummary,
    requires: &str,
    ensures: &str,
) -> Option<bool> {
    let mut pmap = BTreeMap::new();
    let mut porder = Vec::new();
    for (n, t) in &summary.params {
        pmap.insert(n.clone(), t.clone());
        porder.push(n.clone());
    }
    let contract = ContractSpec {
        function: summary.name.clone(),
        params: pmap,
        requires_expr: requires.to_string(),
        ensures_expr: ensures.to_string(),
    };
    let vac = check_non_vacuous_smt(ic.runner, &contract, ic.limits).ok()?;
    if !vac.satisfiable {
        return Some(false);
    }
    let ctx = VerifyRequestContext {
        language: ic.lang.to_string(),
        entry_file: ic.entry.to_path_buf(),
        function_name: summary.name.clone(),
        contract,
        param_order: porder,
        return_type: summary.return_type.clone(),
        strict_spec: false,
        unwind: 16,
        lean_model_path: None,
        theorem_name: None,
        v4_spec_path: None,
        v4_spec_sha256: None,
        v4_proof_path: None,
        v4_auto: false,
        x86_lean_pkg_dir: None,
        binary_artifact: None,
        callee_contracts: BTreeMap::new(),
        limits: ic.limits.clone(),
    };
    match verify_source_function_qfbv(ic.src_text, ic.lang, &ctx, &vac, None) {
        Ok(res) => Some(res.status == AdapterStatus::Proved),
        Err(_) => None,
    }
}

fn mine_safe_requires(ic: &InferCtx<'_>, summary: &SourceFnSummary) -> (String, bool) {
    let mut candidates = Vec::new();
    if !summary.uses_loops && !summary.uses_div_or_mod {
        candidates.push(String::from("true"));
    }
    if summary.uses_loops {
        candidates.push(build_bound_clauses(&summary.params, 16, true, false));
        candidates.push(build_bound_clauses(&summary.params, 8, true, false));
    }
    if summary.uses_div_or_mod {
        candidates.push(build_bound_clauses(&summary.params, 1_000, true, true));
        candidates.push(build_bound_clauses(&summary.params, 100, true, true));
    }
    candidates.push(build_bound_clauses(&summary.params, 10_000, true, false));
    candidates.push(build_bound_clauses(&summary.params, 1_000, false, false));
    if summary.uses_sub && summary.params.len() >= 2 {
        let a = &summary.params[0].0;
        let b = &summary.params[1].0;
        candidates.push(format!(
            "{} && {a} >= {b}",
            build_bound_clauses(&summary.params, 10_000, true, false)
        ));
    }
    candidates.push(build_bound_clauses(&summary.params, 3, true, false));

    for cand in candidates {
        if test_contract_qfbv(ic, summary, &cand, "true") == Some(true) {
            return (cand, true);
        }
    }
    (
        build_bound_clauses(&summary.params, 1_000, true, false),
        false,
    )
}

fn mine_relational_ensures(
    ic: &InferCtx<'_>,
    summary: &SourceFnSummary,
    requires: &str,
) -> Option<String> {
    let mut candidates: Vec<String> = Vec::new();
    let int_params: Vec<&str> = summary
        .params
        .iter()
        .filter(|(_, t)| !is_bool_type(t))
        .map(|(n, _)| n.as_str())
        .collect();

    if is_bool_type(&summary.return_type) {
        for (n, t) in &summary.params {
            if is_bool_type(t) {
                candidates.push(format!("result == {n}"));
                candidates.push(format!("result == (!{n})"));
            }
        }
    } else {
        // Exact algebraic candidates first
        if int_params.len() == 1 {
            let p = int_params[0];
            for k in [0i64, 1, 2, 3, 4, 5, 10] {
                if k > 0 {
                    candidates.push(format!("result == {p} + {k}"));
                    candidates.push(format!("result == {p} * {k}"));
                    candidates.push(format!("result == {p} - {k}"));
                } else {
                    candidates.push(format!("result == {p}"));
                }
            }
        } else if int_params.len() == 2 {
            let (a, b) = (int_params[0], int_params[1]);
            candidates.push(format!("result == {a} + {b}"));
            candidates.push(format!("result == {a} - {b}"));
            candidates.push(format!("result == {b} - {a}"));
            candidates.push(format!("result == min({a}, {b})"));
            candidates.push(format!("result == max({a}, {b})"));
            candidates.push(format!("result == {a} * {b}"));
            candidates.push(format!("result == {a} / {b}"));
        }

        // Test exact templates first (single strong equality beats weaker inequalities!)
        for cand in &candidates {
            if test_contract_qfbv(ic, summary, requires, cand) == Some(true) {
                return Some(cand.clone());
            }
        }

        // Fall back to conjunction of universally valid relational invariants
        let mut rels = Vec::new();
        let mut prop_cands = vec![String::from("result >= 0")];
        for p in &int_params {
            prop_cands.push(format!("result >= {p}"));
            prop_cands.push(format!("result <= {p}"));
        }
        if int_params.len() == 2 {
            let (a, b) = (int_params[0], int_params[1]);
            prop_cands.push(format!("result <= {a} + {b}"));
            prop_cands.push(format!("result >= min({a}, {b})"));
            prop_cands.push(format!("result <= max({a}, {b})"));
        }
        for prop in prop_cands {
            if test_contract_qfbv(ic, summary, requires, &prop) == Some(true) {
                rels.push(prop);
            }
        }
        if !rels.is_empty() {
            return Some(rels.join(" && "));
        }
    }
    None
}

fn render_spec_toml(
    target_name: &str,
    lang: &str,
    entry_rel: &str,
    functions: &[InferredFunctionSpec],
) -> String {
    let mut out = String::new();
    out.push_str("# Draft specification inferred by `cellproof infer-spec`.\n");
    out.push_str("# Review concrete witnesses with `cellproof explain-spec` and sign via `cellproof lock-spec --sign`.\n");
    out.push_str(&format!("target = \"{target_name}\"\n"));
    out.push_str(&format!("language = \"{lang}\"\n"));
    out.push_str(&format!("entry = \"{entry_rel}\"\n"));

    if functions.len() == 1 {
        let f = &functions[0];
        out.push_str(&format!("function = \"{}\"\n", f.function));
        out.push_str(&format!("return_type = \"{}\"\n", f.return_type));
        out.push_str(&format!(
            "requires = \"{}\"\n",
            f.requires.replace('\\', "\\\\").replace('"', "\\\"")
        ));
        out.push_str(&format!(
            "ensures = \"{}\"\n\n",
            f.ensures.replace('\\', "\\\\").replace('"', "\\\"")
        ));
        out.push_str("[params]\n");
        for (pname, pty) in &f.ordered_params {
            out.push_str(&format!("{pname} = \"{pty}\"\n"));
        }
        return out;
    }

    for f in functions {
        out.push_str("\n[[functions]]\n");
        out.push_str(&format!("function = \"{}\"\n", f.function));
        out.push_str(&format!("return_type = \"{}\"\n", f.return_type));
        out.push_str(&format!(
            "requires = \"{}\"\n",
            f.requires.replace('\\', "\\\\").replace('"', "\\\"")
        ));
        out.push_str(&format!(
            "ensures = \"{}\"\n",
            f.ensures.replace('\\', "\\\\").replace('"', "\\\"")
        ));
        out.push_str("[functions.params]\n");
        for (pname, pty) in &f.ordered_params {
            out.push_str(&format!("{pname} = \"{pty}\"\n"));
        }
    }
    out
}

/// Infer mathematically pre-verified `.spec.toml` draft contracts for one or all pure functions
/// in `entry`, complete with `WeakSpec` status and concrete input witnesses.
pub fn infer_specs_for_source(
    runner: &dyn CommandRunner,
    entry: &Path,
    lang_override: Option<&str>,
    fn_filter: Option<&str>,
    limits: &RunnerLimits,
) -> Result<InferSpecReport, String> {
    let src_text = std::fs::read_to_string(entry)
        .map_err(|e| format!("cannot read {}: {e}", entry.display()))?;
    let lang = lang_override
        .map(String::from)
        .or_else(|| infer_language_from_ext(entry).map(String::from))
        .ok_or_else(|| {
            format!(
                "cannot infer language for {} (pass --lang)",
                entry.display()
            )
        })?;

    let mut summaries = inspect_source_functions(&src_text, &lang)?;
    if let Some(wanted) = fn_filter {
        summaries.retain(|s| s.name == wanted);
        if summaries.is_empty() {
            return Err(format!(
                "function '{wanted}' not found in {}",
                entry.display()
            ));
        }
    } else {
        summaries.retain(|s| !s.name.starts_with("__"));
    }
    if summaries.is_empty() {
        return Err(format!(
            "no pure verifiable functions discovered in {}",
            entry.display()
        ));
    }

    let ic = InferCtx {
        runner,
        entry,
        src_text: &src_text,
        lang: &lang,
        limits,
    };
    let mut inferred = Vec::with_capacity(summaries.len());
    for s in &summaries {
        let mut notes = Vec::new();
        let (requires, safe_ok) = mine_safe_requires(&ic, s);
        if !safe_ok {
            notes.push(String::from(
                "could not automatically prove safety under default bounded precondition; review requires manually",
            ));
        }

        let mut ensures = None;
        let mut verified_v2 = false;
        if let Some(hint) = &s.exact_ensures_hint {
            if test_contract_qfbv(&ic, s, &requires, hint) == Some(true) {
                ensures = Some(hint.clone());
                verified_v2 = true;
            }
        }
        if ensures.is_none() {
            if let Some(mined) = mine_relational_ensures(&ic, s, &requires) {
                ensures = Some(mined);
                verified_v2 = true;
            }
        }
        let final_ensures = ensures.unwrap_or_else(|| {
            notes.push(String::from(
                "no non-trivial postcondition automatically synthesized; refine ensures before locking",
            ));
            String::from("true")
        });

        let mut pmap = BTreeMap::new();
        for (pn, pt) in &s.params {
            pmap.insert(pn.clone(), pt.clone());
        }
        let contract = ContractSpec {
            function: s.name.clone(),
            params: pmap,
            requires_expr: requires.clone(),
            ensures_expr: final_ensures.clone(),
        };
        let weak_spec_status =
            match check_weak_spec(runner, &contract, &s.return_type, false, limits) {
                Ok(WeakSpecVerdict::Strong) => String::from("Strong"),
                Ok(WeakSpecVerdict::WeakSpecWarning { detail, .. })
                | Ok(WeakSpecVerdict::WeakSpecRefused { detail, .. }) => {
                    format!("WeakSpecWarning: {detail}")
                }
                Err(e) => format!("Unknown({e})"),
            };
        let witnesses = explain_spec_witnesses(runner, &contract, 2, limits)
            .unwrap_or_default()
            .into_iter()
            .map(|w| w.into_iter().map(|(k, v)| (k, v.display_value())).collect())
            .collect();

        inferred.push(InferredFunctionSpec {
            function: s.name.clone(),
            ordered_params: s.params.clone(),
            return_type: s.return_type.clone(),
            requires,
            ensures: final_ensures,
            verified_v2,
            weak_spec_status,
            witnesses,
            notes,
        });
    }

    let target_name = entry
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("target")
        .to_string();
    let entry_path = entry.to_string_lossy().replace('\\', "/");
    let rendered_spec_toml = render_spec_toml(&target_name, &lang, &entry_path, &inferred);
    let ok = inferred.iter().all(|f| f.verified_v2);

    Ok(InferSpecReport {
        ok,
        target_name,
        language: lang,
        entry_path,
        functions: inferred,
        rendered_spec_toml,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::MockRunner;

    #[test]
    fn infer_spec_synthesizes_strong_verified_multifunction_toml_offline() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("wallet.rs");
        std::fs::write(
            &src,
            "pub fn debit(balance: u64, amount: u64) -> u64 {\n    if amount > balance { 0 } else { balance - amount }\n}\npub fn double_sum(n: u64) -> u64 {\n    let mut s: u64 = 0;\n    for i in 0..n {\n        s = s + 2;\n    }\n    s\n}\n",
        )
        .unwrap();

        let empty_mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let rep = infer_specs_for_source(
            &empty_mock,
            &src,
            Some("rust"),
            None,
            &RunnerLimits::default(),
        )
        .unwrap();
        assert!(rep.ok, "infer failed: {:?}", rep.functions);
        assert_eq!(rep.functions.len(), 2);
        for f in &rep.functions {
            assert!(f.verified_v2, "fn {} not verified", f.function);
            assert_eq!(
                f.weak_spec_status, "Strong",
                "fn {} should infer Strong spec, got {}",
                f.function, f.weak_spec_status
            );
            assert!(!f.witnesses.is_empty());
        }
        assert!(rep.rendered_spec_toml.contains("[[functions]]"));
        assert!(rep.rendered_spec_toml.contains("function = \"debit\""));
        assert!(rep.rendered_spec_toml.contains("function = \"double_sum\""));
    }
}
