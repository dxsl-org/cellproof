// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Rust verifier adapters: Verus (`V2`) and Kani (`V1`/`V2`).

use std::collections::BTreeMap;

use cellproof_core::anticheat::{audit_verus_results, scan_source, ScanOptions};
use cellproof_core::receipt::ObligationRecord;
use cellproof_core::subsets::check_language_subset;
use cellproof_core::vacuity_ast::{expr_to_c_or_rust, parse_predicate};

use crate::adapters::{
    has_nontrivial_contract, resolve_ordered_params, AdapterStatus, AdapterVerifyResult,
    CounterexampleRecord, VerifierAdapter, VerifyRequestContext,
};
use crate::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use crate::runner::{CommandRunner, CommandSpec, RunStatus};
use crate::vacuity_smt::check_non_vacuous_smt;

pub struct VerusAdapter;
pub struct KaniAdapter;

fn spec_type_to_rust(ty: &str) -> Option<&'static str> {
    match ty.trim().to_ascii_lowercase().as_str() {
        "u8" => Some("u8"),
        "u16" => Some("u16"),
        "u32" => Some("u32"),
        "u64" | "nat" => Some("u64"),
        "usize" => Some("usize"),
        "i8" => Some("i8"),
        "i16" => Some("i16"),
        "i32" => Some("i32"),
        "i64" | "int" | "bigint" => Some("i64"),
        "isize" => Some("isize"),
        "bool" | "boolean" => Some("bool"),
        _ => None,
    }
}

/// Synthesize a `verus!` contract wrapper enforcing `.spec.toml`'s `requires`/`ensures`
/// when the source file already uses `verus!`.
pub(crate) fn synthesize_verus_harness(
    ctx: &VerifyRequestContext,
    src_text: &str,
) -> Option<String> {
    if ctx.function_name.starts_with("__cellproof_")
        || !has_nontrivial_contract(ctx)
        || !src_text.contains("verus!")
    {
        return None;
    }
    let req_ast = parse_predicate(&ctx.contract.requires_expr).ok()?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr).ok()?;
    let req_rs = expr_to_c_or_rust(&req_ast, true).ok()?;
    let ens_rs = expr_to_c_or_rust(&ens_ast, true).ok()?;

    let ordered = resolve_ordered_params(ctx, src_text, "rust");
    if ordered.is_empty() {
        return None;
    }
    let mut sig_parts = Vec::with_capacity(ordered.len());
    let mut call_args = Vec::with_capacity(ordered.len());
    for (name, ty) in &ordered {
        let rty = spec_type_to_rust(ty)?;
        sig_parts.push(format!("{name}: {rty}"));
        call_args.push(name.as_str());
    }
    let ret_ty = spec_type_to_rust(&ctx.return_type)?;

    let mut out = String::from(src_text);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("\nverus! {\n");
    out.push_str(&format!(
        "pub fn __cellproof_verus_spec_harness({}) -> (result: {ret_ty})\n",
        sig_parts.join(", ")
    ));
    out.push_str(&format!("    requires\n        {req_rs},\n"));
    out.push_str(&format!("    ensures\n        {ens_rs},\n"));
    out.push_str("{\n");
    out.push_str(&format!(
        "    {}({})\n",
        ctx.function_name,
        call_args.join(", ")
    ));
    out.push_str("}\n} // verus!\n");
    Some(out)
}

/// Synthesize a Kani proof harness enforcing `.spec.toml`'s `requires`/`ensures`
/// with `kani::any()`, `kani::assume(...)`, and `assert!(...)`.
pub(crate) fn synthesize_kani_harness(
    ctx: &VerifyRequestContext,
    src_text: &str,
) -> Option<String> {
    if ctx.function_name.starts_with("__cellproof_") || !has_nontrivial_contract(ctx) {
        return None;
    }
    let req_ast = parse_predicate(&ctx.contract.requires_expr).ok()?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr).ok()?;
    let req_rs = expr_to_c_or_rust(&req_ast, true).ok()?;
    let ens_rs = expr_to_c_or_rust(&ens_ast, true).ok()?;

    let ordered = resolve_ordered_params(ctx, src_text, "rust");
    if ordered.is_empty() {
        return None;
    }
    let mut decls = Vec::with_capacity(ordered.len());
    let mut call_args = Vec::with_capacity(ordered.len());
    for (name, ty) in &ordered {
        let rty = spec_type_to_rust(ty)?;
        decls.push(format!("    let {name}: {rty} = kani::any();"));
        call_args.push(name.as_str());
    }
    let ret_ty =
        if ctx.return_type.trim().eq_ignore_ascii_case("void") || ctx.return_type.trim() == "()" {
            "()"
        } else {
            spec_type_to_rust(&ctx.return_type)?
        };

    let mut out = String::from(src_text);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("\n#[cfg(kani)]\n#[kani::proof]\nfn __cellproof_kani_spec_harness() {\n");
    for d in decls {
        out.push_str(&d);
        out.push('\n');
    }
    out.push_str(&format!("    kani::assume({req_rs});\n"));
    if ret_ty == "()" {
        out.push_str(&format!(
            "    {}({});\n",
            ctx.function_name,
            call_args.join(", ")
        ));
    } else {
        out.push_str(&format!(
            "    let result: {ret_ty} = {}({});\n",
            ctx.function_name,
            call_args.join(", ")
        ));
    }
    out.push_str(&format!("    assert!({ens_rs});\n"));
    out.push_str("}\n");
    Some(out)
}

fn parse_verus_json_output(raw: &str) -> Option<(bool, u64, u64)> {
    // Verus may emit diagnostic lines before/after the JSON object; extract first JSON object.
    let start = raw.find('{')?;
    let end = raw.rfind('}')?;
    let val: serde_json::Value = serde_json::from_str(&raw[start..=end]).ok()?;
    let vr = val.get("verification-results").unwrap_or(&val);
    let success = vr.get("success").and_then(|v| v.as_bool()).unwrap_or(false);
    let verified = vr.get("verified").and_then(|v| v.as_u64()).unwrap_or(0);
    let errors = vr.get("errors").and_then(|v| v.as_u64()).unwrap_or(0);
    Some((success, verified, errors))
}

impl VerifierAdapter for VerusAdapter {
    fn name(&self) -> &'static str {
        "verus"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(lang.to_ascii_lowercase().as_str(), "rust" | "rs")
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
                "verus",
                format!("cannot read {}", ctx.entry_file.display()),
            );
        };

        // 1. Anti-Cheat Layer-1
        let ac = scan_source(&src_text, "rust", &src_label, ScanOptions::default()).unwrap();
        if !ac.passed {
            let msg = ac
                .violations
                .iter()
                .map(|v| format!("{}:{} [{}] {}", v.file, v.line, v.rule_id, v.message))
                .collect::<Vec<_>>()
                .join("\n");
            return AdapterVerifyResult::blocked(AdapterStatus::AntiCheatBlocked, "verus", msg);
        }

        // 2. Subset Gate
        let sub = check_language_subset(&src_text, "rust", &src_label).unwrap();
        if !sub.in_subset {
            let mut r = AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-rust-subset",
                AdapterVerifyResult::format_subset_findings(&sub.findings).join("\n"),
            );
            r.subset_findings = AdapterVerifyResult::format_subset_findings(&sub.findings);
            return r;
        }

        // 3. Non-Vacuity + WeakSpec Gate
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
                WeakSpecVerdict::WeakSpecWarning { detail, .. } => {
                    weak_warning = Some(detail);
                }
                WeakSpecVerdict::Strong => {}
            }
        }

        // 4. Invoke Verus (`--crate-type=lib --output-json`), synthesizing a `verus!`
        // spec wrapper when source uses `verus!` and `.spec.toml` carries a contract.
        let _verus_tmp;
        let verus_target = if has_nontrivial_contract(ctx) {
            let synth_path = synthesize_verus_harness(ctx, &src_text).and_then(|harness_code| {
                let tmp = tempfile::tempdir().ok()?;
                let hp = tmp.path().join("verus_spec_harness.rs");
                std::fs::write(&hp, &harness_code).ok()?;
                Some((tmp, hp.to_string_lossy().into_owned()))
            });
            if let Some((tmp, hp_str)) = synth_path {
                _verus_tmp = Some(tmp);
                hp_str
            } else {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    "rust",
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                return AdapterVerifyResult::blocked(
                    AdapterStatus::SubsetRefused,
                    "verus",
                    "cannot synthesize Verus contract harness for nontrivial .spec.toml contract and source_qfbv fallback refused",
                );
            }
        } else {
            _verus_tmp = None;
            ctx.entry_file.to_string_lossy().into_owned()
        };

        let outcome = runner.run(
            &CommandSpec::new(
                "verus",
                ["--crate-type=lib", "--output-json", &verus_target],
            ),
            &ctx.limits,
        );
        let combined = format!("{}\n{}", outcome.stdout, outcome.stderr)
            .trim()
            .to_string();
        match outcome.status {
            RunStatus::ToolUnavailable => {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    "rust",
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                return AdapterVerifyResult::blocked(
                    AdapterStatus::ToolUnavailable,
                    "verus",
                    combined,
                );
            }
            RunStatus::Timeout | RunStatus::Cancelled => {
                return AdapterVerifyResult::blocked(AdapterStatus::Timeout, "verus", combined);
            }
            _ => {}
        }

        // 5. Layer-2 Verus JSON audit
        if let Some((success, verified, errors)) = parse_verus_json_output(&outcome.stdout) {
            let audit = audit_verus_results(success, verified, errors, &src_label);
            if outcome.status == RunStatus::Success && audit.passed {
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
                            detail: format!("verified={verified} errors=0"),
                            elapsed_ms: outcome.elapsed_ms,
                            function: ctx.function_name.clone(),
                            kind: String::from("contract"),
                            obligation_id: format!("{}::verus_contract", ctx.function_name),
                            solver: String::from("verus+z3"),
                            status: String::from("Proved"),
                        },
                    ],
                    counterexamples: Vec::new(),
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("verus"),
                    verifier_version: String::from("verus-z3"),
                    artifact_path: None,
                    artifact_sha256: None,
                    raw_output: combined,
                    weak_spec_warning: weak_warning,
                };
            }
        }

        let prop = combined
            .lines()
            .find(|l| l.contains("postcondition not satisfied") || l.contains("assertion failed"))
            .unwrap_or("Verus verification obligation failed")
            .trim()
            .to_string();
        AdapterVerifyResult {
            status: AdapterStatus::Counterexample,
            assurance_level: String::from("V0"),
            obligations: vec![ObligationRecord {
                detail: prop.clone(),
                elapsed_ms: outcome.elapsed_ms,
                function: ctx.function_name.clone(),
                kind: String::from("contract"),
                obligation_id: format!("{}::verus_contract", ctx.function_name),
                solver: String::from("verus+z3"),
                status: String::from("Counterexample"),
            }],
            counterexamples: vec![CounterexampleRecord {
                function: ctx.function_name.clone(),
                file: src_label,
                line: 1,
                property_violated: prop,
                inputs: BTreeMap::new(),
                trace_summary: combined.clone(),
            }],
            subset_findings: Vec::new(),
            verifier_tool: String::from("verus"),
            verifier_version: String::from("verus-z3"),
            artifact_path: None,
            artifact_sha256: None,
            raw_output: combined,
            weak_spec_warning: weak_warning,
        }
    }
}

impl VerifierAdapter for KaniAdapter {
    fn name(&self) -> &'static str {
        "kani"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(lang.to_ascii_lowercase().as_str(), "rust-kani" | "kani")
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
                "kani",
                "cannot read source",
            );
        };
        let ac = scan_source(&src_text, "rust", &src_label, ScanOptions::default()).unwrap();
        if !ac.passed {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "kani",
                ac.violations
                    .iter()
                    .map(|v| format!("[{}] {}", v.rule_id, v.message))
                    .collect::<Vec<_>>()
                    .join("\n"),
            );
        }
        let sub = check_language_subset(&src_text, "rust", &src_label).unwrap();
        if !sub.in_subset {
            let mut r = AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-rust-subset",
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
                WeakSpecVerdict::WeakSpecWarning { detail, .. } => {
                    weak_warning = Some(detail);
                }
                WeakSpecVerdict::Strong => {}
            }
        }

        let _kani_tmp;
        let (kani_args, synthesized) = if has_nontrivial_contract(ctx) {
            let synth = synthesize_kani_harness(ctx, &src_text).and_then(|harness_code| {
                let tmp = tempfile::tempdir().ok()?;
                let hp = tmp.path().join("kani_spec_harness.rs");
                std::fs::write(&hp, &harness_code).ok()?;
                Some((tmp, hp.to_string_lossy().into_owned()))
            });
            if let Some((tmp, hp_str)) = synth {
                _kani_tmp = Some(tmp);
                (
                    vec![
                        String::from("--output-format=terse"),
                        String::from("--harness"),
                        String::from("__cellproof_kani_spec_harness"),
                        hp_str,
                    ],
                    true,
                )
            } else {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    "rust",
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                return AdapterVerifyResult::blocked(
                    AdapterStatus::SubsetRefused,
                    "kani",
                    "cannot synthesize Kani contract harness for nontrivial .spec.toml contract and source_qfbv fallback refused",
                );
            }
        } else {
            _kani_tmp = None;
            (
                vec![
                    String::from("--output-format=terse"),
                    ctx.entry_file.to_string_lossy().into_owned(),
                ],
                false,
            )
        };

        let outcome = runner.run(&CommandSpec::new("kani", kani_args), &ctx.limits);
        let combined = format!("{}\n{}", outcome.stdout, outcome.stderr)
            .trim()
            .to_string();
        match outcome.status {
            RunStatus::ToolUnavailable => {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    "rust",
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                AdapterVerifyResult::blocked(AdapterStatus::ToolUnavailable, "kani", combined)
            }
            RunStatus::Timeout | RunStatus::Cancelled => {
                AdapterVerifyResult::blocked(AdapterStatus::Timeout, "kani", combined)
            }
            RunStatus::Success if combined.contains("VERIFICATION:- SUCCESSFUL") => {
                AdapterVerifyResult {
                    status: AdapterStatus::Proved,
                    assurance_level: String::from(if synthesized { "V2" } else { "V1" }),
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
                            kind: String::from(if synthesized { "contract" } else { "safety" }),
                            obligation_id: format!("{}::kani_bmc", ctx.function_name),
                            solver: String::from("kani+cbmc"),
                            status: String::from("Proved"),
                        },
                    ],
                    counterexamples: Vec::new(),
                    subset_findings: Vec::new(),
                    verifier_tool: String::from("kani"),
                    verifier_version: String::from("kani-bmc"),
                    artifact_path: None,
                    artifact_sha256: None,
                    raw_output: combined,
                    weak_spec_warning: weak_warning,
                }
            }
            _ => AdapterVerifyResult {
                status: AdapterStatus::Counterexample,
                assurance_level: String::from("V0"),
                obligations: vec![ObligationRecord {
                    detail: String::from("Kani verification failed"),
                    elapsed_ms: outcome.elapsed_ms,
                    function: ctx.function_name.clone(),
                    kind: String::from("safety"),
                    obligation_id: format!("{}::kani_bmc", ctx.function_name),
                    solver: String::from("kani+cbmc"),
                    status: String::from("Counterexample"),
                }],
                counterexamples: vec![CounterexampleRecord {
                    function: ctx.function_name.clone(),
                    file: src_label,
                    line: 1,
                    property_violated: String::from("Kani property check failed"),
                    inputs: BTreeMap::new(),
                    trace_summary: combined.clone(),
                }],
                subset_findings: Vec::new(),
                verifier_tool: String::from("kani"),
                verifier_version: String::from("kani-bmc"),
                artifact_path: None,
                artifact_sha256: None,
                raw_output: combined,
                weak_spec_warning: weak_warning,
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::runner::{MockRunner, RunOutcome, RunnerLimits};
    use cellproof_core::vacuity_ast::ContractSpec;

    #[test]
    fn kani_and_verus_synthesize_ordered_contract_harnesses() {
        let tmp = tempfile::tempdir().unwrap();
        let kani_src = tmp.path().join("math.rs");
        let kani_text = "pub fn sub(x: u64, a: u64) -> u64 { x - a }\n";
        std::fs::write(&kani_src, kani_text).unwrap();

        let mut params = BTreeMap::new();
        params.insert(String::from("a"), String::from("u64"));
        params.insert(String::from("x"), String::from("u64"));
        let kani_ctx = VerifyRequestContext {
            language: String::from("rust-kani"),
            entry_file: kani_src,
            function_name: String::from("sub"),
            contract: ContractSpec {
                function: String::from("sub"),
                params: params.clone(),
                requires_expr: String::from("x >= a"),
                ensures_expr: String::from("result == x - a"),
            },
            param_order: Vec::new(),
            return_type: String::from("u64"),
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
            limits: RunnerLimits::default(),
        };

        let k_harness = synthesize_kani_harness(&kani_ctx, kani_text).unwrap();
        assert!(k_harness.contains("#[kani::proof]"));
        assert!(k_harness.contains("kani::assume((x >= a));"));
        assert!(k_harness.contains("let result: u64 = sub(x, a);"));
        assert!(k_harness.contains("assert!((result == (x - a)));"));

        let unavail = RunOutcome {
            status: RunStatus::ToolUnavailable,
            stdout: String::new(),
            stderr: String::new(),
            elapsed_ms: 0,
        };
        let k_mock = MockRunner::new(
            ["kani"],
            vec![
                unavail.clone(),
                unavail.clone(),
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("VERIFICATION:- SUCCESSFUL\n"),
                    stderr: String::new(),
                    elapsed_ms: 6,
                },
            ],
        );
        let k_res = KaniAdapter.verify(&k_mock, &kani_ctx);
        assert_eq!(k_res.status, AdapterStatus::Proved);
        assert_eq!(k_res.assurance_level, "V2");
        let k_calls = k_mock.recorded_specs();
        let k_call = k_calls.iter().find(|c| c.program == "kani").unwrap();
        assert!(k_call
            .args
            .windows(2)
            .any(|w| w[0] == "--harness" && w[1] == "__cellproof_kani_spec_harness"));

        // Verus harness synthesis when source contains `verus!`
        let verus_src = tmp.path().join("vmath.rs");
        let verus_text =
            "use vstd::prelude::*;\nverus! {\npub fn sub(x: u64, a: u64) -> (r: u64) requires x >= a ensures r == x - a { x - a }\n}\n";
        std::fs::write(&verus_src, verus_text).unwrap();
        let mut verus_ctx = kani_ctx.clone();
        verus_ctx.language = String::from("rust");
        verus_ctx.entry_file = verus_src;

        let v_harness = synthesize_verus_harness(&verus_ctx, verus_text).unwrap();
        assert!(v_harness
            .contains("pub fn __cellproof_verus_spec_harness(x: u64, a: u64) -> (result: u64)"));
        assert!(v_harness.contains("sub(x, a)"));

        let v_mock = MockRunner::new(
            ["verus"],
            vec![
                unavail.clone(),
                unavail,
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from(
                        r#"{"verification-results":{"success":true,"verified":2,"errors":0}}"#,
                    ),
                    stderr: String::new(),
                    elapsed_ms: 8,
                },
            ],
        );
        let v_res = VerusAdapter.verify(&v_mock, &verus_ctx);
        assert_eq!(v_res.status, AdapterStatus::Proved);
        let v_calls = v_mock.recorded_specs();
        let v_call = v_calls.iter().find(|c| c.program == "verus").unwrap();
        assert!(v_call
            .args
            .iter()
            .any(|a| a.ends_with("verus_spec_harness.rs")));
    }
}
