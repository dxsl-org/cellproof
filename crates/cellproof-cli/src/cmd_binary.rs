// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof inspect-bin`: Multi-format binary inspection (`B1`) and automated SMT `QF_BV`
//! machine-code verification (`B2`) across ELF64, PE32+, and Mach-O 64.

use std::path::PathBuf;
use std::process::ExitCode;

use cellproof_core::binary::TargetTriple;
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::adapters::AdapterStatus;
use cellproof_engine::binary_verify::{verify_binary_b1, verify_binary_b2_smt, BinaryCheckOptions};
use cellproof_engine::runner::container::ContainerRunner;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::wsl::WslRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};

use crate::cmd_verify::load_spec_toml;

pub struct InspectBinOpts {
    pub binary: PathBuf,
    pub function: Option<String>,
    pub spec: Option<PathBuf>,
    pub target: Option<String>,
    pub require_hardening: bool,
    pub strict_spec: bool,
    pub runner: String,
    pub json: bool,
}

pub fn run_inspect_bin(opts: InspectBinOpts) -> ExitCode {
    let expected_target = match &opts.target {
        Some(t) => match TargetTriple::parse(t) {
            Ok(parsed) => Some(parsed),
            Err(e) => {
                eprintln!("cellproof inspect-bin: {e}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    if let Some(spec_path) = &opts.spec {
        let spec_doc = match load_spec_toml(spec_path) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("cellproof inspect-bin: {e}");
                return ExitCode::from(1);
            }
        };
        let fn_name = opts
            .function
            .clone()
            .or(spec_doc.function)
            .or(spec_doc.target)
            .unwrap_or_else(|| String::from("main"));
        let contract = ContractSpec {
            function: fn_name,
            params: spec_doc.params,
            requires_expr: spec_doc.requires,
            ensures_expr: spec_doc.ensures,
        };
        let runner: Box<dyn CommandRunner> = match opts.runner.to_ascii_lowercase().as_str() {
            "local" => Box::new(LocalSandboxedRunner::new()),
            "wsl" => Box::new(WslRunner::new(None)),
            "docker" => Box::new(ContainerRunner::new(
                "docker",
                "cellproof-toolchains:latest",
            )),
            other => {
                eprintln!("cellproof inspect-bin: unknown runner '{other}'");
                return ExitCode::from(2);
            }
        };
        let res = verify_binary_b2_smt(
            runner.as_ref(),
            &opts.binary,
            &contract,
            &spec_doc.param_order,
            &spec_doc.return_type,
            opts.strict_spec,
            expected_target,
            &RunnerLimits::default(),
        );
        if opts.json {
            println!("{}", serde_json::to_string_pretty(&res).unwrap());
        } else {
            println!(
                "cellproof inspect-bin (B1+B2): verdict={:?} assurance={} tool={}",
                res.status, res.assurance_level, res.verifier_tool
            );
            for cex in &res.counterexamples {
                eprintln!(
                    "COUNTEREXAMPLE {}: {} inputs={:?}",
                    cex.function, cex.property_violated, cex.inputs
                );
            }
        }
        return if res.status == AdapterStatus::Proved {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    let b1_opts = BinaryCheckOptions {
        expected_target,
        function_name: opts.function,
        require_hardening: opts.require_hardening,
    };
    match verify_binary_b1(&opts.binary, &b1_opts) {
        Ok((dto, _ob)) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&dto).unwrap());
            } else {
                println!(
                    "cellproof inspect-bin (B1): OK format={} arch={} abi={} nx={} pie={} relro_cfg={} cprf={}",
                    dto.format,
                    dto.arch,
                    dto.abi,
                    dto.hardening.nx_or_dep,
                    dto.hardening.pie_or_aslr,
                    dto.hardening.relro_or_cfg,
                    dto.proof_note.as_ref().map_or("none", |n| n.assurance_level.as_str())
                );
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": err }))
                        .unwrap()
                );
            } else {
                eprintln!("cellproof inspect-bin: {err}");
            }
            ExitCode::from(1)
        }
    }
}
