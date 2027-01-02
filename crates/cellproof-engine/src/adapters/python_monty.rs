// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Strict Typed Monty-Python adapter (`CrossHair` + Z3) shared by Cellos `cells/runtimes/python`
//! and Haily `code_run` Monty overlay pre-apply semantic checks.

use std::collections::BTreeMap;

use cellproof_core::anticheat::{scan_source, ScanOptions};
use cellproof_core::receipt::ObligationRecord;
use cellproof_core::subsets::python_monty::check_python_monty_subset;
use cellproof_core::vacuity_ast::{expr_to_python, parse_predicate, type_bounds};

use crate::adapters::{
    has_nontrivial_contract, resolve_ordered_params, AdapterStatus, AdapterVerifyResult,
    CounterexampleRecord, VerifierAdapter, VerifyRequestContext,
};
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::runner::{CommandRunner, CommandSpec, RunStatus};
use crate::vacuity_smt::check_non_vacuous_smt;

pub struct CrossHairMontyAdapter;

fn spec_type_to_py(ty: &str) -> &'static str {
    match ty.trim().to_ascii_lowercase().as_str() {
        "bool" | "boolean" => "bool",
        "str" | "&str" | "string" => "str",
        _ => "int",
    }
}

/// Synthesize a CrossHair/icontract Python harness enforcing `.spec.toml`'s `requires`/`ensures`
/// with source-ordered parameters.
pub(crate) fn synthesize_python_harness(
    ctx: &VerifyRequestContext,
    src_text: &str,
) -> Option<String> {
    if ctx.function_name.starts_with("__cellproof_") || !has_nontrivial_contract(ctx) {
        return None;
    }
    let req_ast = parse_predicate(&ctx.contract.requires_expr).ok()?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr).ok()?;
    let req_py = expr_to_python(&req_ast).ok()?;
    let ens_py = expr_to_python(&ens_ast).ok()?;

    let ordered = resolve_ordered_params(ctx, src_text, "python");
    if ordered.is_empty() {
        return None;
    }

    let mut req_clauses = Vec::new();
    let mut param_names = Vec::with_capacity(ordered.len());
    let mut sig_parts = Vec::with_capacity(ordered.len());
    for (name, ty) in &ordered {
        let py_ty = spec_type_to_py(ty);
        param_names.push(name.as_str());
        sig_parts.push(format!("{name}: {py_ty}"));
        let lower = ty.trim().to_ascii_lowercase();
        if !matches!(lower.as_str(), "int" | "bigint") {
            if let Some((lo, hi)) = type_bounds(&lower) {
                req_clauses.push(format!("({lo} <= {name} <= {hi})"));
            }
        }
    }
    req_clauses.push(format!("({req_py})"));

    let ret_py = spec_type_to_py(&ctx.return_type);
    let params_csv = param_names.join(", ");
    let req_combined = req_clauses.join(" and ");

    let mut out = String::from(src_text);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("\nimport icontract as __cp_icontract\n\n");
    out.push_str(&format!(
        "@__cp_icontract.require(lambda {params_csv}: {req_combined})\n"
    ));
    out.push_str(&format!(
        "@__cp_icontract.ensure(lambda result, {params_csv}: ({ens_py}))\n"
    ));
    out.push_str(&format!(
        "def __cellproof_monty_spec_harness({}) -> {ret_py}:\n",
        sig_parts.join(", ")
    ));
    out.push_str(&format!("    return {}({params_csv})\n", ctx.function_name));
    Some(out)
}

/// Parse CrossHair lines of the form:
/// `<file>:<line>: error: <msg> when calling <fn>(a = 1, b = -2)`
pub fn parse_crosshair_counterexamples(
    output: &str,
    default_fn: &str,
    default_file: &str,
) -> Vec<CounterexampleRecord> {
    let mut cexs = Vec::new();
    for raw in output.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        if let Some((loc, after_err)) = line.split_once(": error:") {
            if let Some((f_part, ln_part)) = loc.rsplit_once(':') {
                if let Ok(line_no) = ln_part.trim().parse::<usize>() {
                    let msg = after_err.trim();
                    let (prop, fn_name, inputs) =
                        if let Some((p, call_part)) = msg.split_once("when calling ") {
                            let call = call_part.trim();
                            if let Some((fn_n, rest)) = call.split_once('(') {
                                let args_str = rest.strip_suffix(')').unwrap_or(rest);
                                let mut map = BTreeMap::new();
                                for (idx, part) in args_str.split(',').enumerate() {
                                    let trimmed = part.trim();
                                    if let Some((k, v)) = trimmed.split_once('=') {
                                        map.insert(k.trim().to_string(), v.trim().to_string());
                                    } else if !trimmed.is_empty() {
                                        map.insert(format!("arg{idx}"), trimmed.to_string());
                                    }
                                }
                                (p.trim().to_string(), fn_n.trim().to_string(), map)
                            } else {
                                (msg.to_string(), default_fn.to_string(), BTreeMap::new())
                            }
                        } else {
                            (msg.to_string(), default_fn.to_string(), BTreeMap::new())
                        };
                    cexs.push(CounterexampleRecord {
                        function: fn_name,
                        file: f_part.trim().to_string(),
                        line: line_no,
                        property_violated: prop,
                        inputs,
                        trace_summary: line.to_string(),
                    });
                }
            }
        }
    }
    if cexs.is_empty() && !output.trim().is_empty() {
        cexs.push(CounterexampleRecord {
            function: default_fn.to_string(),
            file: default_file.to_string(),
            line: 1,
            property_violated: String::from("CrossHair symbolic check failed"),
            inputs: BTreeMap::new(),
            trace_summary: output
                .lines()
                .rev()
                .find(|l| !l.trim().is_empty())
                .unwrap_or("")
                .to_string(),
        });
    }
    cexs
}

impl VerifierAdapter for CrossHairMontyAdapter {
    fn name(&self) -> &'static str {
        "crosshair-monty"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(lang.to_ascii_lowercase().as_str(), "python" | "py")
    }

    fn verify(
        &self,
        runner: &dyn CommandRunner,
        ctx: &VerifyRequestContext,
    ) -> AdapterVerifyResult {
        let src_label = ctx.entry_file.to_string_lossy().replace('\\', "/");
        let Ok(src_text) = std::fs::read_to_string(&ctx.entry_file) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "crosshair+z3",
                format!("cannot read {}", ctx.entry_file.display()),
            );
        };

        let ac = scan_source(&src_text, "python", &src_label, ScanOptions::default()).unwrap();
        if !ac.passed {
            let msg = ac
                .violations
                .iter()
                .map(|v| format!("{}:{} [{}] {}", v.file, v.line, v.rule_id, v.message))
                .collect::<Vec<_>>()
                .join("\n");
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "crosshair+z3",
                msg,
            );
        }

        let sub = check_python_monty_subset(&src_text, &src_label);
        if !sub.in_subset {
            let mut r = AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-monty-subset-gate",
                AdapterVerifyResult::format_subset_findings(&sub.findings).join("\n"),
            );
            r.subset_findings = AdapterVerifyResult::format_subset_findings(&sub.findings);
            return r;
        }

        let vac = match check_non_vacuous_smt(runner, &ctx.contract, &ctx.limits) {
            Ok(v) if v.satisfiable => v,
            Ok(v) => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::VacuousSpec,
                    &v.engine,
                    v.reason,
                );
            }
            Err(e) => {
                return AdapterVerifyResult::blocked(AdapterStatus::VacuousSpec, "vacuity", e);
            }
        };
        let mut weak_warning = vac.weak_spec_warning.clone();
        if let Ok(wv) = check_weak_spec(
            runner,
            &ctx.contract,
            &ctx.return_type,
            ctx.strict_spec,
            &ctx.limits,
        ) {
            match wv {
                WeakSpecVerdict::WeakSpecRefused { detail, .. } => {
                    return AdapterVerifyResult::blocked(
                        AdapterStatus::WeakSpecRefused,
                        "mutation-sanity",
                        detail,
                    );
                }
                WeakSpecVerdict::WeakSpecWarning { detail, .. } => weak_warning = Some(detail),
                WeakSpecVerdict::Strong => {}
            }
        }

        let _harness_tmp;
        let check_path = if has_nontrivial_contract(ctx) {
            let synth = synthesize_python_harness(ctx, &src_text).and_then(|harness_code| {
                let tmp = tempfile::tempdir().ok()?;
                let hp = tmp.path().join("__cellproof_monty_harness.py");
                std::fs::write(&hp, &harness_code).ok()?;
                Some((tmp, hp.to_string_lossy().into_owned()))
            });
            if let Some((tmp, hp_str)) = synth {
                _harness_tmp = Some(tmp);
                hp_str
            } else {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    "python",
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                return AdapterVerifyResult::blocked(
                    AdapterStatus::SubsetRefused,
                    "crosshair",
                    "cannot synthesize CrossHair contract harness for nontrivial .spec.toml contract and source_qfbv fallback refused",
                );
            }
        } else {
            _harness_tmp = None;
            ctx.entry_file.to_string_lossy().into_owned()
        };

        let mut cmd = CommandSpec::new(
            "crosshair",
            ["check", "--per_condition_timeout=10", &check_path],
        );
        if let Some(parent) = ctx.entry_file.parent() {
            cmd = cmd.with_cwd(parent.to_path_buf());
        }
        let outcome = runner.run(&cmd, &ctx.limits);
        let combined = format!("{}\n{}", outcome.stdout, outcome.stderr)
            .trim()
            .to_string();
        match outcome.status {
            RunStatus::ToolUnavailable => {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    "python",
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                return AdapterVerifyResult::blocked(
                    AdapterStatus::ToolUnavailable,
                    "crosshair",
                    combined,
                );
            }
            RunStatus::Timeout | RunStatus::Cancelled => {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::Timeout,
                    "crosshair+z3",
                    combined,
                );
            }
            RunStatus::Success if outcome.stdout.trim().is_empty() => {
                return AdapterVerifyResult {
                    status: AdapterStatus::Proved,
                    assurance_level: String::from("V2"),
                    obligations: vec![
                        ObligationRecord {
                            detail: format!("witness={:?}", vac.witness),
                            elapsed_ms: 1,
                            function: ctx.function_name.clone(),
                            kind: String::from("vacuity_sat"),
                            obligation_id: format!("{}::vacuity_sat", ctx.function_name),
                            solver: vac.engine,
                            status: String::from("Proved"),
                        },
                        ObligationRecord {
                            detail: String::new(),
                            elapsed_ms: outcome.elapsed_ms,
                            function: ctx.function_name.clone(),
                            kind: String::from("contract"),
                            obligation_id: format!("{}::symbolic_contract", ctx.function_name),
                            solver: String::from("crosshair+z3"),
                            status: String::from("Proved"),
                        },
                    ],
                    counterexamples: Vec::new(),
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("crosshair+z3"),
                    verifier_version: String::from("crosshair-z3"),
                    artifact_path: None,
                    artifact_sha256: None,
                    raw_output: String::from("CROSSHAIR VERIFIED"),
                    weak_spec_warning: weak_warning,
                };
            }
            _ => {}
        }

        let cexs = parse_crosshair_counterexamples(&combined, &ctx.function_name, &src_label);
        let prop = cexs
            .first()
            .map(|c| c.property_violated.clone())
            .unwrap_or_else(|| String::from("CrossHair failed"));
        AdapterVerifyResult {
            status: AdapterStatus::Counterexample,
            assurance_level: String::from("V0"),
            obligations: vec![ObligationRecord {
                detail: prop,
                elapsed_ms: outcome.elapsed_ms,
                function: ctx.function_name.clone(),
                kind: String::from("contract"),
                obligation_id: format!("{}::symbolic_contract", ctx.function_name),
                solver: String::from("crosshair+z3"),
                status: String::from("Counterexample"),
            }],
            counterexamples: cexs,
            subset_findings: Vec::new(),
            verifier_tool: String::from("crosshair+z3"),
            verifier_version: String::from("crosshair-z3"),
            artifact_path: None,
            artifact_sha256: None,
            raw_output: combined,
            weak_spec_warning: weak_warning,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_crosshair_counterexample_inputs() {
        let out = "/tmp/quota.py:14: error: Postcondition failed when calling debit(balance = 5, amount = 9)\n";
        let cexs = parse_crosshair_counterexamples(out, "debit", "quota.py");
        assert_eq!(cexs.len(), 1);
        assert_eq!(cexs[0].function, "debit");
        assert_eq!(cexs[0].line, 14);
        assert_eq!(cexs[0].inputs.get("balance").map(String::as_str), Some("5"));
        assert_eq!(cexs[0].inputs.get("amount").map(String::as_str), Some("9"));
    }

    #[test]
    fn python_monty_synthesizes_icontract_harness_for_crosshair() {
        use cellproof_core::vacuity_ast::ContractSpec;
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("debit.py");
        let src_text = "def sub(x: int, a: int) -> int:\n    return x - a\n";
        std::fs::write(&src, src_text).unwrap();

        let mut params = BTreeMap::new();
        params.insert(String::from("a"), String::from("int"));
        params.insert(String::from("x"), String::from("int"));
        let ctx = VerifyRequestContext {
            language: String::from("python"),
            entry_file: src,
            function_name: String::from("sub"),
            contract: ContractSpec {
                function: String::from("sub"),
                params,
                requires_expr: String::from("x >= a"),
                ensures_expr: String::from("result == x - a"),
            },
            param_order: Vec::new(),
            return_type: String::from("int"),
            strict_spec: false,
            unwind: 8,
            lean_model_path: None,
            theorem_name: None,
            v4_spec_path: None,
            v4_spec_sha256: None,
            v4_proof_path: None,
            v4_auto: false,
            x86_lean_pkg_dir: None,
            binary_artifact: None,
            callee_contracts: BTreeMap::new(),
            limits: crate::runner::RunnerLimits::default(),
        };

        let harness = synthesize_python_harness(&ctx, src_text).unwrap();
        assert!(harness.contains("@__cp_icontract.require(lambda x, a:"));
        assert!(
            harness.contains("@__cp_icontract.ensure(lambda result, x, a: ((result == (x - a))))")
        );
        assert!(harness.contains("return sub(x, a)"));

        let unavail = crate::runner::RunOutcome {
            status: RunStatus::ToolUnavailable,
            stdout: String::new(),
            stderr: String::new(),
            elapsed_ms: 0,
        };
        let mock = crate::runner::MockRunner::new(
            ["crosshair"],
            vec![
                unavail.clone(),
                unavail,
                crate::runner::RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 4,
                },
            ],
        );
        let res = CrossHairMontyAdapter.verify(&mock, &ctx);
        assert_eq!(res.status, AdapterStatus::Proved);
        let calls = mock.recorded_specs();
        let ch = calls.iter().find(|c| c.program == "crosshair").unwrap();
        assert!(ch
            .args
            .iter()
            .any(|a| a.ends_with("__cellproof_monty_harness.py")));
    }
}
