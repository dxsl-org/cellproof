// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof fuzz`: Hybrid Dynamic Spec-Guided Property Fuzzer + `ASAN`/`UBSAN` Runner (`v0.20.0`).
//!
//! Strictly caps `assurance_level` at `"V1"` (`DynamicPassed`) or `"V0"` (`Counterexample` /
//! `SkippedToolUnavailable`) — dynamic fuzzing NEVER grants `V2`/`V3`/`V4`.

use std::path::PathBuf;
use std::process::ExitCode;

use cellproof_core::subsets::extract_function_param_order;
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::RunnerLimits;
use cellproof_engine::source_fuzz::{fuzz_source_target, FuzzOptions, FuzzReport, SanitizerMode};
use serde_json::json;

use crate::cmd_scan::infer_language;
use crate::cmd_verify::load_spec_toml;

#[derive(Clone, Debug)]
pub struct FuzzCliOpts {
    pub entry: PathBuf,
    pub spec: Option<PathBuf>,
    pub function: Option<String>,
    pub lang: Option<String>,
    pub runs: usize,
    pub seed: u64,
    pub sanitizer: String,
    pub json: bool,
}

pub fn execute_fuzz(opts: &FuzzCliOpts) -> Result<FuzzReport, String> {
    let san = SanitizerMode::parse(&opts.sanitizer)?;
    let mut contract: Option<ContractSpec> = None;
    let mut param_order: Vec<String> = Vec::new();
    let mut return_type: Option<String> = None;
    let mut lang_eff = opts.lang.clone();
    let mut fn_eff = opts.function.clone();

    if let Some(ref spec_path) = opts.spec {
        let doc = load_spec_toml(spec_path)?;
        if lang_eff.is_none() {
            lang_eff = doc.language.clone();
        }
        let funcs = doc.resolved_functions(opts.function.as_deref())?;
        let f = funcs
            .into_iter()
            .next()
            .ok_or_else(|| format!("no function found in spec {}", spec_path.display()))?;
        fn_eff = Some(f.function.clone());
        return_type = Some(f.return_type.clone());
        let src_lang = lang_eff
            .clone()
            .or_else(|| infer_language(&opts.entry).map(String::from))
            .unwrap_or_else(|| String::from("rust"));
        param_order = if !f.param_order.is_empty() {
            f.param_order.clone()
        } else if let Ok(src) = std::fs::read_to_string(&opts.entry) {
            let ord = extract_function_param_order(&src_lang, &src, &f.function);
            if ord.is_empty() {
                f.params.keys().cloned().collect()
            } else {
                ord
            }
        } else {
            f.params.keys().cloned().collect()
        };
        contract = Some(ContractSpec {
            function: f.function,
            params: f.params,
            requires_expr: f.requires,
            ensures_expr: f.ensures,
        });
    }

    let runner = LocalSandboxedRunner::new();
    fuzz_source_target(
        &runner,
        &FuzzOptions {
            entry: opts.entry.clone(),
            language: lang_eff,
            function: fn_eff,
            contract,
            param_order,
            return_type,
            runs: opts.runs.max(1),
            seed: opts.seed,
            sanitizer: san,
            limits: RunnerLimits::default(),
        },
    )
}

pub fn run_fuzz(opts: FuzzCliOpts) -> ExitCode {
    match execute_fuzz(&opts) {
        Ok(rep) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap_or_default());
            } else {
                println!(
                    "cellproof fuzz: verdict={:?} assurance={} fn={} lang={} runs={} sanitizer={} elapsed={}ms",
                    rep.verdict,
                    rep.assurance_level,
                    rep.function,
                    rep.language,
                    rep.runs_executed,
                    rep.sanitizer_active,
                    rep.elapsed_ms
                );
                println!("  detail: {}", rep.detail);
                if let Some(ref ce) = rep.counterexample {
                    let inputs = ce
                        .inputs
                        .iter()
                        .map(|(k, v)| format!("{k}={v}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    println!("  failure_kind: {}", ce.failure_kind);
                    if !inputs.is_empty() {
                        println!("  counterexample: {inputs}");
                    }
                    if let Some(ref trace) = ce.sanitizer_trace {
                        let first_lines: Vec<&str> = trace.lines().take(12).collect();
                        println!("  trace:\n    {}", first_lines.join("\n    "));
                    }
                }
            }
            if rep.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(err) => {
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({ "ok": false, "error": err }))
                        .unwrap_or_default()
                );
            } else {
                eprintln!("cellproof fuzz error: {err}");
            }
            ExitCode::from(2)
        }
    }
}
