// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof cegis`: Structured Auto-CEGIS diagnostics (`diagnose`) and bounded automated
//! repair loops (`run`) for Haily, Omy, CellOS, Claude Code, OpenCode, and custom agents.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use cellproof_core::binary::{looks_like_binary, TargetTriple};
use cellproof_core::subsets::extract_function_param_order;
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::cegis::{
    diagnose_for_cegis, run_cegis_loop, CegisDiagnoseOpts, CegisFailureClass, CegisFeedbackPacket,
    CegisLoopOpts, CommandCegisSynthesizer, RunnerBoundSynthesizer,
};
use cellproof_engine::compiler::FunctionVerifyTarget;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};

use crate::cmd_lock::enforce_workspace_lock_policy;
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
    enforce_workspace_lock_policy(
        root,
        opts.lock.as_deref(),
        opts.pubkey.as_deref(),
        None,
        None,
        &[opts.spec.as_path()],
    )?;
    let spec_doc = load_spec_toml(&opts.spec)?;
    let entry_is_bin = std::fs::read(&opts.entry)
        .map(|b| looks_like_binary(&b))
        .unwrap_or(false);
    let lang = opts
        .lang
        .clone()
        .or_else(|| spec_doc.language.clone())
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
    let mut resolved = spec_doc.resolved_functions(opts.function.as_deref())?;
    let src_text_opt = (!entry_is_bin && opts.entry.is_file())
        .then(|| std::fs::read_to_string(&opts.entry).ok())
        .flatten();
    let resolve_po = |f_name: &str, spec_po: Vec<String>| -> Vec<String> {
        if let Some(src) = &src_text_opt {
            let extracted = extract_function_param_order(src, &lang, f_name);
            if !extracted.is_empty() {
                return extracted;
            }
        }
        spec_po
    };
    let first = resolved.remove(0);
    let first_po = resolve_po(&first.function, first.param_order);
    let extra_contracts: Vec<FunctionVerifyTarget> = resolved
        .into_iter()
        .map(|f| {
            let po = resolve_po(&f.function, f.param_order);
            FunctionVerifyTarget {
                contract: ContractSpec {
                    function: f.function,
                    params: f.params,
                    requires_expr: f.requires,
                    ensures_expr: f.ensures,
                },
                param_order: po,
                return_type: f.return_type,
            }
        })
        .collect();

    let contract = ContractSpec {
        function: first.function,
        params: first.params,
        requires_expr: first.requires,
        ensures_expr: first.ensures,
    };

    Ok(diagnose_for_cegis(
        runner,
        &CegisDiagnoseOpts {
            entry: opts.entry.clone(),
            spec_path: opts.spec.clone(),
            language: lang,
            contract,
            param_order: first_po,
            return_type: first.return_type,
            extra_contracts,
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
    if let Err(e) = enforce_workspace_lock_policy(
        Path::new("."),
        opts.lock.as_deref(),
        opts.pubkey.as_deref(),
        None,
        None,
        &[opts.spec.as_path()],
    ) {
        eprintln!("cellproof cegis run: {e}");
        return ExitCode::from(1);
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
        .or_else(|| spec_doc.language.clone())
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
    let mut resolved = match spec_doc.resolved_functions(opts.function.as_deref()) {
        Ok(f) if !f.is_empty() => f,
        Ok(_) => {
            eprintln!("cellproof cegis run: spec defines zero functions");
            return ExitCode::from(1);
        }
        Err(e) => {
            eprintln!("cellproof cegis run: {e}");
            return ExitCode::from(1);
        }
    };
    let src_text_opt = opts
        .entry
        .is_file()
        .then(|| std::fs::read_to_string(&opts.entry).ok())
        .flatten();
    let resolve_po = |f_name: &str, spec_po: Vec<String>| -> Vec<String> {
        if let Some(src) = &src_text_opt {
            let extracted = extract_function_param_order(src, &lang, f_name);
            if !extracted.is_empty() {
                return extracted;
            }
        }
        spec_po
    };
    let first = resolved.remove(0);
    let first_po = resolve_po(&first.function, first.param_order);
    let extra_contracts: Vec<FunctionVerifyTarget> = resolved
        .into_iter()
        .map(|f| {
            let po = resolve_po(&f.function, f.param_order);
            FunctionVerifyTarget {
                contract: ContractSpec {
                    function: f.function,
                    params: f.params,
                    requires_expr: f.requires,
                    ensures_expr: f.ensures,
                },
                param_order: po,
                return_type: f.return_type,
            }
        })
        .collect();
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
            function: first.function,
            params: first.params,
            requires_expr: first.requires,
            ensures_expr: first.ensures,
        },
        param_order: first_po,
        return_type: first.return_type,
        extra_contracts,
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
