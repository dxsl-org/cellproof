// SPDX-License-Identifier: Apache-2.0 OR MIT
//! ESBMC v8.9 adapter for C (`posix-shim`/`mlibc`) and C++17 (`cpp-hosted`, ADR-0034).

use std::collections::BTreeMap;

use cellproof_core::anticheat::{
    audit_bmc_invocation, audit_preprocessed_c_cpp, scan_source, ScanOptions,
};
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

pub struct EsbmcAdapter;

fn spec_type_to_c(ty: &str) -> Option<(&'static str, &'static str, &'static str)> {
    // Returns (c_type, nondet_fn, nondet_ret_type)
    match ty.trim().to_ascii_lowercase().as_str() {
        "u8" => Some(("uint8_t", "nondet_uchar", "unsigned char")),
        "u16" => Some(("uint16_t", "nondet_ushort", "unsigned short")),
        "u32" => Some(("uint32_t", "nondet_uint", "unsigned int")),
        "u64" | "usize" | "nat" => Some(("uint64_t", "nondet_ulonglong", "unsigned long long")),
        "i8" => Some(("int8_t", "nondet_char", "signed char")),
        "i16" => Some(("int16_t", "nondet_short", "short")),
        "i32" => Some(("int32_t", "nondet_int", "int")),
        "i64" | "isize" | "int" | "bigint" => Some(("int64_t", "nondet_longlong", "long long")),
        "bool" | "boolean" => Some(("bool", "nondet_bool", "bool")),
        _ => None,
    }
}

/// Synthesize an ESBMC C/C++ contract harness enforcing `.spec.toml`'s `requires`/`ensures`
/// with `__ESBMC_assume` and `__ESBMC_assert` using ABI-ordered parameters.
pub(crate) fn synthesize_esbmc_harness(
    ctx: &VerifyRequestContext,
    src_text: &str,
    lang: &str,
) -> Option<String> {
    if ctx.function_name.starts_with("__cellproof_") || !has_nontrivial_contract(ctx) {
        return None;
    }
    let req_ast = parse_predicate(&ctx.contract.requires_expr).ok()?;
    let ens_ast = parse_predicate(&ctx.contract.ensures_expr).ok()?;
    let req_c = expr_to_c_or_rust(&req_ast, false).ok()?;
    let ens_c = expr_to_c_or_rust(&ens_ast, false).ok()?;

    let ordered = resolve_ordered_params(ctx, src_text, lang);
    if ordered.is_empty() {
        return None;
    }
    let mut param_specs = Vec::with_capacity(ordered.len());
    for (name, ty) in &ordered {
        let mapped = spec_type_to_c(ty)?;
        param_specs.push((name.as_str(), mapped));
    }
    let ret_c = if ctx.return_type.trim().eq_ignore_ascii_case("void") {
        "void"
    } else {
        spec_type_to_c(&ctx.return_type)?.0
    };

    let entry_include = ctx
        .entry_file
        .to_string_lossy()
        .replace('\\', "/")
        .replace('"', "\\\"");

    let mut out = String::new();
    out.push_str("#include <stdint.h>\n#include <stddef.h>\n#include <stdbool.h>\n");
    if lang == "cpp" {
        out.push_str("extern \"C\" {\n");
    }
    out.push_str("extern void __ESBMC_assume(bool);\n");
    out.push_str("extern void __ESBMC_assert(bool, const char *);\n");
    let mut declared_nondet = std::collections::BTreeSet::new();
    for (_, (_, nd_fn, nd_ret)) in &param_specs {
        if declared_nondet.insert(*nd_fn) {
            out.push_str(&format!("extern {nd_ret} {nd_fn}(void);\n"));
        }
    }
    if lang == "cpp" {
        out.push_str("}\n");
    }
    out.push_str(&format!("#include \"{entry_include}\"\n\n"));
    out.push_str("void __cellproof_esbmc_spec_harness(void) {\n");
    let mut call_args = Vec::with_capacity(param_specs.len());
    for (pname, (c_ty, nd_fn, _)) in &param_specs {
        out.push_str(&format!("    {c_ty} {pname} = ({c_ty}){nd_fn}();\n"));
        call_args.push(*pname);
    }
    out.push_str(&format!("    __ESBMC_assume({req_c});\n"));
    if ret_c == "void" {
        out.push_str(&format!(
            "    {}({});\n",
            ctx.function_name,
            call_args.join(", ")
        ));
    } else {
        out.push_str(&format!(
            "    {ret_c} result = {}({});\n",
            ctx.function_name,
            call_args.join(", ")
        ));
    }
    out.push_str(&format!(
        "    __ESBMC_assert({ens_c}, \"cellproof spec.toml ensures\");\n"
    ));
    out.push_str("}\n");
    Some(out)
}

pub fn parse_esbmc_counterexample(
    output: &str,
    default_fn: &str,
    default_file: &str,
) -> CounterexampleRecord {
    let mut fn_name = default_fn.to_string();
    let mut file_name = default_file.to_string();
    let mut line_no = 1usize;
    let mut prop = String::from("assertion / safety violation");
    let mut inputs = BTreeMap::new();

    let lines: Vec<&str> = output.lines().collect();
    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if let Some(after_file) = trimmed.strip_prefix("file ") {
            let parts: Vec<&str> = after_file.split_whitespace().collect();
            if parts.len() >= 5 && parts[1] == "line" && parts[3] == "function" {
                file_name = parts[0].to_string();
                if let Ok(ln) = parts[2].parse::<usize>() {
                    line_no = ln;
                }
                fn_name = parts[4].to_string();
                if let Some(next_line) = lines.get(idx + 1) {
                    if !next_line.trim().is_empty() {
                        prop = next_line.trim().to_string();
                    }
                }
                continue;
            }
        }
        if let Some((lhs, rhs)) = trimmed.split_once('=') {
            let var = lhs.trim();
            if !var.is_empty()
                && !var.starts_with("__")
                && var.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && inputs.len() < 12
            {
                inputs.insert(
                    var.to_string(),
                    rhs.trim().trim_end_matches(';').to_string(),
                );
            }
        }
    }

    let tail = lines
        .iter()
        .rev()
        .take(12)
        .copied()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect::<Vec<_>>()
        .join("\n");
    CounterexampleRecord {
        function: fn_name,
        file: file_name,
        line: line_no,
        property_violated: prop,
        inputs,
        trace_summary: tail,
    }
}

impl VerifierAdapter for EsbmcAdapter {
    fn name(&self) -> &'static str {
        "esbmc"
    }

    fn supports_language(&self, lang: &str) -> bool {
        matches!(lang.to_ascii_lowercase().as_str(), "c" | "cpp" | "c++")
    }

    fn verify(
        &self,
        runner: &dyn CommandRunner,
        ctx: &VerifyRequestContext,
    ) -> AdapterVerifyResult {
        let lang = if ctx.language.eq_ignore_ascii_case("c") {
            "c"
        } else {
            "cpp"
        };
        let src_label = ctx.entry_file.to_string_lossy().replace('\\', "/");
        let Ok(src_text) = std::fs::read_to_string(&ctx.entry_file) else {
            return AdapterVerifyResult::blocked(
                AdapterStatus::Failed,
                "esbmc",
                "cannot read source",
            );
        };

        let ac1 = scan_source(&src_text, lang, &src_label, ScanOptions::default()).unwrap();
        if !ac1.passed {
            return AdapterVerifyResult::blocked(
                AdapterStatus::AntiCheatBlocked,
                "esbmc",
                ac1.violations
                    .iter()
                    .map(|v| format!("{}:{} [{}] {}", v.file, v.line, v.rule_id, v.message))
                    .collect::<Vec<_>>()
                    .join("\n"),
            );
        }

        let sub = check_language_subset(&src_text, lang, &src_label).unwrap();
        if !sub.in_subset {
            let mut r = AdapterVerifyResult::blocked(
                AdapterStatus::SubsetRefused,
                "cellproof-subset-gate",
                AdapterVerifyResult::format_subset_findings(&sub.findings).join("\n"),
            );
            r.subset_findings = AdapterVerifyResult::format_subset_findings(&sub.findings);
            return r;
        }

        // Layer-2 preprocessor macro-smuggling audit (`clang -E`, skipping system header blocks)
        let cc = if lang == "cpp" { "clang++" } else { "clang" };
        let std_flag = if lang == "cpp" {
            "-std=c++17"
        } else {
            "-std=c11"
        };
        let pp = runner.run(
            &CommandSpec::new(cc, ["-E", std_flag, &ctx.entry_file.to_string_lossy()]),
            &ctx.limits,
        );
        if pp.status == RunStatus::Success {
            let mut user_lines = Vec::new();
            let mut in_sys = false;
            for line in pp.stdout.lines() {
                if line.starts_with("# ") {
                    let parts: Vec<&str> = line.split('"').collect();
                    if parts.len() >= 3 {
                        let hdr = parts[1];
                        let flags: Vec<&str> = parts[2].split_whitespace().collect();
                        in_sys = flags.contains(&"3") || hdr.starts_with("/usr/");
                    }
                    continue;
                }
                if !in_sys {
                    user_lines.push(line);
                }
            }
            let ac2 = audit_preprocessed_c_cpp(&user_lines.join("\n"), lang, &src_label).unwrap();
            if !ac2.passed {
                return AdapterVerifyResult::blocked(
                    AdapterStatus::AntiCheatBlocked,
                    "clang-E+anticheat",
                    ac2.violations
                        .iter()
                        .map(|v| format!("[{}] {}", v.rule_id, v.message))
                        .collect::<Vec<_>>()
                        .join("\n"),
                );
            }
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

        let unwind_str = ctx.unwind.max(1).to_string();
        let entry_str = ctx.entry_file.to_string_lossy().into_owned();
        let _harness_tmp;
        let (target_file, target_fn, include_parent) = if has_nontrivial_contract(ctx) {
            let synth = synthesize_esbmc_harness(ctx, &src_text, lang).and_then(|harness_code| {
                let tmp = tempfile::tempdir().ok()?;
                let ext = if lang == "cpp" { "cpp" } else { "c" };
                let hp = tmp.path().join(format!("esbmc_spec_harness.{ext}"));
                std::fs::write(&hp, &harness_code).ok()?;
                Some((tmp, hp.to_string_lossy().into_owned()))
            });
            if let Some((tmp, hp_str)) = synth {
                _harness_tmp = Some(tmp);
                (
                    hp_str,
                    String::from("__cellproof_esbmc_spec_harness"),
                    ctx.entry_file
                        .parent()
                        .map(|p| p.to_string_lossy().into_owned()),
                )
            } else {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    lang,
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                return AdapterVerifyResult::blocked(
                    AdapterStatus::SubsetRefused,
                    "esbmc",
                    "cannot synthesize ESBMC contract harness for nontrivial .spec.toml contract and source_qfbv fallback refused",
                );
            }
        } else {
            _harness_tmp = None;
            (entry_str.clone(), ctx.function_name.clone(), None)
        };

        let mut args = vec![target_file];
        if let Some(inc_dir) = include_parent {
            args.push(String::from("-I"));
            args.push(inc_dir);
        }
        args.extend([
            String::from("--function"),
            target_fn,
            String::from("--unwind"),
            unwind_str,
            String::from("--overflow-check"),
            String::from("--memory-leak-check"),
        ]);
        if lang == "cpp" {
            args.push(String::from("--std"));
            args.push(String::from("c++17"));
        }

        let outcome = runner.run(&CommandSpec::new("esbmc", args.clone()), &ctx.limits);
        let combined = format!("{}\n{}", outcome.stdout, outcome.stderr)
            .trim()
            .to_string();
        match outcome.status {
            RunStatus::ToolUnavailable => {
                if let Ok(res) = crate::source_qfbv::verify_source_function_qfbv(
                    &src_text,
                    lang,
                    ctx,
                    &vac,
                    weak_warning.clone(),
                ) {
                    return res;
                }
                return AdapterVerifyResult::blocked(
                    AdapterStatus::ToolUnavailable,
                    "esbmc",
                    combined,
                );
            }
            RunStatus::Timeout | RunStatus::Cancelled => {
                return AdapterVerifyResult::blocked(AdapterStatus::Timeout, "esbmc", combined);
            }
            _ => {}
        }

        let mut argv_refs = vec!["esbmc"];
        argv_refs.extend(args.iter().map(String::as_str));
        let bmc_audit = audit_bmc_invocation(&argv_refs, &combined, &src_label);
        if outcome.status == RunStatus::Success
            && bmc_audit.passed
            && combined.contains("VERIFICATION SUCCESSFUL")
        {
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
                        obligation_id: format!("{}::bmc_safety", ctx.function_name),
                        solver: String::from("esbmc"),
                        status: String::from("Proved"),
                    },
                ],
                counterexamples: Vec::new(),
                subset_findings: Vec::new(),
                verifier_tool: String::from("esbmc"),
                verifier_version: String::from("esbmc"),
                artifact_path: None,
                artifact_sha256: None,
                raw_output: combined,
                weak_spec_warning: weak_warning,
            };
        }

        let cex = parse_esbmc_counterexample(&combined, &ctx.function_name, &src_label);
        AdapterVerifyResult {
            status: AdapterStatus::Counterexample,
            assurance_level: String::from("V0"),
            obligations: vec![ObligationRecord {
                detail: cex.property_violated.clone(),
                elapsed_ms: outcome.elapsed_ms,
                function: ctx.function_name.clone(),
                kind: String::from("contract"),
                obligation_id: format!("{}::bmc_safety", ctx.function_name),
                solver: String::from("esbmc"),
                status: String::from("Counterexample"),
            }],
            counterexamples: vec![cex],
            subset_findings: Vec::new(),
            verifier_tool: String::from("esbmc"),
            verifier_version: String::from("esbmc"),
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
    use crate::runner::{MockRunner, RunOutcome, RunnerLimits};
    use cellproof_core::vacuity_ast::ContractSpec;

    #[test]
    fn esbmc_synthesizes_ordered_contract_harness_and_invokes_driver() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("math.c");
        let src_text = "uint64_t sub(uint64_t x, uint64_t a) { return x - a; }\n";
        std::fs::write(&src, src_text).unwrap();

        let mut params = BTreeMap::new();
        params.insert(String::from("a"), String::from("u64"));
        params.insert(String::from("x"), String::from("u64"));
        let ctx = VerifyRequestContext {
            language: String::from("c"),
            entry_file: src.clone(),
            function_name: String::from("sub"),
            contract: ContractSpec {
                function: String::from("sub"),
                params,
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

        let harness = synthesize_esbmc_harness(&ctx, src_text, "c").unwrap();
        assert!(harness.contains("__ESBMC_assume((x >= a));"));
        assert!(harness.contains("uint64_t result = sub(x, a);"));
        assert!(harness.contains("__ESBMC_assert((result == (x - a))"));

        // MockRunner responses: 1) clang -E, 2) z3 vacuity (fallback AST), 3) z3 weak-spec (skip), 4) esbmc
        let unavail = RunOutcome {
            status: RunStatus::ToolUnavailable,
            stdout: String::new(),
            stderr: String::new(),
            elapsed_ms: 0,
        };
        let mock = MockRunner::new(
            ["clang", "esbmc"],
            vec![
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: src_text.to_string(),
                    stderr: String::new(),
                    elapsed_ms: 1,
                },
                unavail.clone(),
                unavail,
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("VERIFICATION SUCCESSFUL\n"),
                    stderr: String::new(),
                    elapsed_ms: 5,
                },
            ],
        );

        let res = EsbmcAdapter.verify(&mock, &ctx);
        assert_eq!(res.status, AdapterStatus::Proved);
        let calls = mock.recorded_specs();
        let esbmc_call = calls.iter().find(|c| c.program == "esbmc").unwrap();
        assert!(esbmc_call
            .args
            .windows(2)
            .any(|w| w[0] == "--function" && w[1] == "__cellproof_esbmc_spec_harness"));
        assert!(esbmc_call.args.iter().any(|a| a == "-I"));
    }
}
