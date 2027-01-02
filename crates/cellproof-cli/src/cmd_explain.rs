// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof explain-spec`: generates concrete positive & boundary input witnesses from a
//! `.spec.toml` contract so human reviewers can sanity-check the specification before signing.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::mutation_sanity::{check_weak_spec, WeakSpecVerdict};
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};
use cellproof_engine::vacuity_smt::explain_spec_witnesses;
use serde::Serialize;

use crate::cmd_verify::load_spec_toml;

#[derive(Clone, Debug, Serialize)]
pub struct ExplainFunctionDto {
    pub function: String,
    pub requires: String,
    pub ensures: String,
    pub weak_spec_verdict: String,
    pub witnesses: Vec<BTreeMap<String, String>>,
}

#[derive(Serialize)]
pub struct ExplainSpecDto {
    pub function: String,
    pub requires: String,
    pub ensures: String,
    pub weak_spec_verdict: String,
    pub witnesses: Vec<BTreeMap<String, String>>,
    pub functions: Vec<ExplainFunctionDto>,
}

#[cfg_attr(not(feature = "mcp"), allow(dead_code))]
pub fn explain_spec_with_runner(
    runner: &dyn CommandRunner,
    spec_path: &Path,
    count: usize,
) -> Result<ExplainSpecDto, String> {
    explain_spec_with_runner_filtered(runner, spec_path, None, count)
}

pub fn explain_spec_with_runner_filtered(
    runner: &dyn CommandRunner,
    spec_path: &Path,
    function_filter: Option<&str>,
    count: usize,
) -> Result<ExplainSpecDto, String> {
    let doc = load_spec_toml(spec_path)?;
    let fns = doc.resolved_functions(function_filter)?;
    if fns.is_empty() {
        return Err(String::from("spec defines zero functions"));
    }
    let limits = RunnerLimits::default();
    let mut explained = Vec::with_capacity(fns.len());
    for f in fns {
        let contract = ContractSpec {
            function: f.function.clone(),
            params: f.params,
            requires_expr: f.requires.clone(),
            ensures_expr: f.ensures.clone(),
        };
        let raw_witnesses = explain_spec_witnesses(runner, &contract, count.max(2), &limits)?;
        let witnesses = raw_witnesses
            .into_iter()
            .map(|w| w.into_iter().map(|(k, v)| (k, v.display_value())).collect())
            .collect();
        let weak = match check_weak_spec(runner, &contract, &f.return_type, false, &limits)? {
            WeakSpecVerdict::Strong => String::from("Strong"),
            WeakSpecVerdict::WeakSpecWarning { detail, .. } => format!("WeakSpecWarning: {detail}"),
            WeakSpecVerdict::WeakSpecRefused { detail, .. } => format!("WeakSpecRefused: {detail}"),
        };
        explained.push(ExplainFunctionDto {
            function: f.function,
            requires: f.requires,
            ensures: f.ensures,
            weak_spec_verdict: weak,
            witnesses,
        });
    }
    let first = explained[0].clone();
    Ok(ExplainSpecDto {
        function: first.function,
        requires: first.requires,
        ensures: first.ensures,
        weak_spec_verdict: first.weak_spec_verdict,
        witnesses: first.witnesses,
        functions: explained,
    })
}

pub fn run_explain(
    spec_path: &Path,
    function_filter: Option<&str>,
    count: usize,
    as_json: bool,
) -> ExitCode {
    let runner = LocalSandboxedRunner::new();
    match explain_spec_with_runner_filtered(&runner, spec_path, function_filter, count) {
        Ok(dto) => {
            if as_json {
                println!("{}", serde_json::to_string_pretty(&dto).unwrap());
            } else {
                for f in &dto.functions {
                    println!(
                        "Spec `{}`:\n  requires: {}\n  ensures:  {}\n  strength: {}",
                        f.function, f.requires, f.ensures, f.weak_spec_verdict
                    );
                    for (idx, w) in f.witnesses.iter().enumerate() {
                        println!("  witness #{}: {:?}", idx + 1, w);
                    }
                }
            }
            if dto.functions.iter().any(|f| f.witnesses.is_empty()) {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!("cellproof explain-spec: {e}");
            ExitCode::from(1)
        }
    }
}
