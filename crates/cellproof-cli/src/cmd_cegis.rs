// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof cegis`: Structured Auto-CEGIS diagnostics (`diagnose`) and bounded automated
//! repair loops (`run`) for Haily, Omy, CellOS, Claude Code, OpenCode, and custom agents.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use cellproof_core::binary::{looks_like_binary, TargetTriple};
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::cegis::{
    diagnose_for_cegis, run_cegis_loop, CegisDiagnoseOpts, CegisFailureClass, CegisFeedbackPacket,
    CegisLoopOpts, CommandCegisSynthesizer, RunnerBoundSynthesizer,
};
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};

use crate::cmd_lock::verify_lock_file;
use crate::cmd_scan::infer_language;
use crate::cmd_verify::load_spec_toml;

pub struct CegisDiagnoseCliOpts {
    pub entry: PathBuf,
    pub spec: PathBuf,
    pub binary: Option<PathBuf>,
    pub lock: Option<PathBuf>,
    pub pubkey: Option<PathBuf>,
    pub lang: Option<String>,
    pub function: Option<String>,
    pub strict_spec: bool,
    pub iteration: u32,
    pub max_iters: u32,
    pub json: bool,
}

pub struct CegisRunCliOpts {
    pub entry: PathBuf,
    pub spec: PathBuf,
    pub agent_cmd: String,
    pub lock: Option<PathBuf>,
    pub pubkey: Option<PathBuf>,
    pub lang: Option<String>,
    pub function: Option<String>,
    pub target: Option<String>,
    pub out_dir: PathBuf,
    pub receipt_out: Option<PathBuf>,
    pub max_iters: u32,
    pub verify_binary: bool,
    pub strict_spec: bool,
    pub no_rollback: bool,
    pub json: bool,
}

pub fn execute_cegis_diagnose_with_runner(
    runner: &dyn CommandRunner,
    opts: &CegisDiagnoseCliOpts,
) -> Result<CegisFeedbackPacket, String> {
    execute_cegis_diagnose_with_runner_in_root(runner, opts, Path::new("."))
}

pub fn execute_cegis_diagnose_with_runner_in_root(
    runner: &dyn CommandRunner,
    opts: &CegisDiagnoseCliOpts,
    root: &Path,
) -> Result<CegisFeedbackPacket, String> {
    if let Some(lock_path) = &opts.lock {
        verify_lock_file(lock_path, opts.pubkey.as_deref(), None, root)?;
    }
    let spec_doc = load_spec_toml(&opts.spec)?;
    let entry_is_bin = std::fs::read(&opts.entry)
        .map(|b| looks_like_binary(&b))
        .unwrap_or(false);
    let lang = opts
        .lang
        .clone()
        .or(spec_doc.language)
        .or_else(|| {
            if entry_is_bin {
                Some(String::from("binary"))
            } else {
                infer_language(&opts.entry).map(String::from)
            }
        })
        .ok_or_else(|| {
            format!(
                "cannot infer language for {} (pass --lang)",
                opts.entry.display()
            )
        })?;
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

    Ok(diagnose_for_cegis(
        runner,
        &CegisDiagnoseOpts {
            entry: opts.entry.clone(),
            spec_path: opts.spec.clone(),
            language: lang,
            contract,
            param_order: spec_doc.param_order,
            return_type: spec_doc.return_type,
            binary_path: opts.binary.clone(),
            strict_spec: opts.strict_spec,
            iteration: opts.iteration,
            max_iters: opts.max_iters,
            limits: RunnerLimits::default(),
        },
    ))
}

pub fn run_cegis_diagnose(opts: CegisDiagnoseCliOpts) -> ExitCode {
    let runner = LocalSandboxedRunner::new();
    match execute_cegis_diagnose_with_runner(&runner, &opts) {
        Ok(packet) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&packet).unwrap());
            } else {
                println!(
                    "cellproof cegis diagnose: status={:?} assurance={} fn={} iter={}/{}",
                    packet.status,
                    packet.assurance_level,
                    packet.function,
                    packet.iteration,
                    packet.max_iters
                );
                for cex in &packet.counterexamples {
                    eprintln!(
                        "  CEX {}: {} inputs={:?}",
                        cex.function, cex.property_violated, cex.inputs
                    );
                }
                for dir in &packet.repair_directives {
                    println!("  DIRECTIVE: {dir}");
                }
            }
            if packet.status == CegisFailureClass::Proved {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(err) => {
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": err }))
                        .unwrap()
                );
            } else {
                eprintln!("cellproof cegis diagnose: {err}");
            }
            ExitCode::from(1)
        }
    }
}

pub fn run_cegis_run(opts: CegisRunCliOpts) -> ExitCode {
    if let Some(lock_path) = &opts.lock {
        if let Err(e) = verify_lock_file(lock_path, opts.pubkey.as_deref(), None, Path::new(".")) {
            eprintln!("cellproof cegis run: {e}");
            return ExitCode::from(1);
        }
    }
    let spec_doc = match load_spec_toml(&opts.spec) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("cellproof cegis run: {e}");
            return ExitCode::from(1);
        }
    };
    let lang = match opts
        .lang
        .clone()
        .or(spec_doc.language)
        .or_else(|| infer_language(&opts.entry).map(String::from))
    {
        Some(l) => l,
        None => {
            eprintln!(
                "cellproof cegis run: cannot infer language for {} (pass --lang)",
                opts.entry.display()
            );
            return ExitCode::from(2);
        }
    };
    let fn_name = opts
        .function
        .clone()
        .or(spec_doc.function)
        .or(spec_doc.target)
        .unwrap_or_else(|| String::from("main"));
    let target = match &opts.target {
        Some(t) => match TargetTriple::parse(t) {
            Ok(parsed) => parsed,
            Err(e) => {
                eprintln!("cellproof cegis run: {e}");
                return ExitCode::from(2);
            }
        },
        None => TargetTriple::host_default(),
    };
    let cmd_synth = match CommandCegisSynthesizer::from_shell_command(&opts.agent_cmd) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("cellproof cegis run: {e}");
            return ExitCode::from(2);
        }
    };
    let runner = LocalSandboxedRunner::new();
    let mut synth = RunnerBoundSynthesizer {
        runner: &runner,
        inner: cmd_synth,
    };
    let loop_opts = CegisLoopOpts {
        entry: opts.entry.clone(),
        spec_path: opts.spec.clone(),
        language: lang,
        contract: ContractSpec {
            function: fn_name,
            params: spec_doc.params,
            requires_expr: spec_doc.requires,
            ensures_expr: spec_doc.ensures,
        },
        param_order: spec_doc.param_order,
        return_type: spec_doc.return_type,
        target,
        out_dir: opts.out_dir.clone(),
        project_root: PathBuf::from("."),
        max_iters: opts.max_iters,
        verify_binary: opts.verify_binary,
        strict_spec: opts.strict_spec,
        rollback_on_fail: !opts.no_rollback,
        limits: RunnerLimits::default(),
    };

    match run_cegis_loop(&runner, &mut synth, &loop_opts) {
        Ok(rep) => {
            if let (Some(out_p), Some(receipt)) = (&opts.receipt_out, &rep.receipt) {
                if let Ok(pretty) = receipt.to_pretty_json() {
                    if let Some(parent) = out_p.parent() {
                        if !parent.as_os_str().is_empty() {
                            let _ = std::fs::create_dir_all(parent);
                        }
                    }
                    let _ = std::fs::write(out_p, pretty);
                }
            }
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!(
                    "cellproof cegis run: ok={} iters={} assurance={} artifact={}",
                    rep.ok,
                    rep.iterations_used,
                    rep.assurance_level,
                    rep.artifact_path.as_deref().unwrap_or("-")
                );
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
                    serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": err }))
                        .unwrap()
                );
            } else {
                eprintln!("cellproof cegis run: {err}");
            }
            ExitCode::from(1)
        }
    }
}
