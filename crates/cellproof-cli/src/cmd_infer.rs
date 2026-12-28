// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof infer-spec`: Automatically infer mathematically pre-verified `.spec.toml` draft
//! contracts (single- or multi-function `[[functions]]`) with concrete witnesses for human review.

use std::path::PathBuf;
use std::process::ExitCode;

use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::RunnerLimits;
use cellproof_engine::spec_infer::infer_specs_for_source;

pub struct InferSpecCliOpts {
    pub entry: PathBuf,
    pub lang: Option<String>,
    pub function: Option<String>,
    pub out: Option<PathBuf>,
    pub json: bool,
}

pub fn run_infer_spec(opts: InferSpecCliOpts) -> ExitCode {
    let runner = LocalSandboxedRunner::new();
    match infer_specs_for_source(
        &runner,
        &opts.entry,
        opts.lang.as_deref(),
        opts.function.as_deref(),
        &RunnerLimits::default(),
    ) {
        Ok(rep) => {
            if let Some(out_p) = &opts.out {
                if let Some(p) = out_p.parent() {
                    if !p.as_os_str().is_empty() {
                        let _ = std::fs::create_dir_all(p);
                    }
                }
                if let Err(e) = std::fs::write(out_p, &rep.rendered_spec_toml) {
                    eprintln!("cellproof infer-spec: write {}: {e}", out_p.display());
                    return ExitCode::from(1);
                }
            }
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                if let Some(out_p) = &opts.out {
                    println!(
                        "cellproof infer-spec: wrote {} ({} function(s), ok={})",
                        out_p.display(),
                        rep.functions.len(),
                        rep.ok
                    );
                } else {
                    println!("{}", rep.rendered_spec_toml);
                }
                for f in &rep.functions {
                    eprintln!(
                        "  fn {}: verified_v2={} strength={} witnesses={}",
                        f.function,
                        f.verified_v2,
                        f.weak_spec_status,
                        f.witnesses.len()
                    );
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
                    serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": err }))
                        .unwrap()
                );
            } else {
                eprintln!("cellproof infer-spec: {err}");
            }
            ExitCode::from(1)
        }
    }
}
