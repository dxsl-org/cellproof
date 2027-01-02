// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof hunt`: Zero-Spec Symbolic Bug Hunter (`v0.18.0`).
//!
//! Scans one or more source files or directories across Rust, Zig, C, C++, Python, and TypeScript
//! without requiring any `.spec.toml` contract and proves absence of panics, overflows, divide-by-zero,
//! shift UB, array/slice OOB, and `.unwrap()` traps (`VerifiedSafe`, RUP-checked) OR reports
//! concrete crashing counterexamples pinned to the exact source line (`BugFound`, 0% false positives).

use std::path::PathBuf;
use std::process::ExitCode;

use cellproof_engine::bug_hunt::{
    hunt_source_paths, render_hunt_sarif, HuntOptions, HuntSuiteReport,
};
use serde_json::json;

#[derive(Clone, Debug)]
pub struct HuntCliOpts {
    pub paths: Vec<PathBuf>,
    pub lang: Option<String>,
    pub function: Option<String>,
    pub unwind: u32,
    pub timeout_ms: u32,
    pub jobs: Option<usize>,
    pub format: String,
    pub json: bool,
}

pub fn execute_hunt(opts: &HuntCliOpts) -> Result<HuntSuiteReport, String> {
    hunt_source_paths(&HuntOptions {
        paths: opts.paths.clone(),
        lang_override: opts.lang.clone(),
        function_filter: opts.function.clone(),
        unwind: opts.unwind.clamp(1, 64),
        timeout_ms: opts.timeout_ms.clamp(500, 120_000),
        jobs: opts.jobs,
    })
}

pub fn run_hunt(opts: HuntCliOpts) -> ExitCode {
    let want_sarif = opts.format.eq_ignore_ascii_case("sarif");
    let want_json = opts.json || opts.format.eq_ignore_ascii_case("json");
    match execute_hunt(&opts) {
        Ok(report) => {
            if want_sarif {
                println!("{}", render_hunt_sarif(&report));
            } else if want_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).unwrap_or_default()
                );
            } else {
                for f in &report.findings {
                    let inputs = f
                        .counterexample_inputs
                        .iter()
                        .map(|(k, v)| format!("{k}={v}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    println!(
                        "[BUG] {}:{} `{}` ({}): {}",
                        f.file, f.line, f.function, f.bug_class, f.message
                    );
                    if !inputs.is_empty() {
                        println!("      counterexample: {inputs}");
                    }
                }
                println!(
                    "cellproof hunt: files={} functions={} verified_safe={} bugs_found={} inconclusive={} skipped={}",
                    report.files_scanned,
                    report.functions_analyzed,
                    report.verified_safe,
                    report.bugs_found,
                    report.unwind_inconclusive,
                    report.skipped_unsupported
                );
            }
            if report.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(err) => {
            if want_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&json!({ "ok": false, "error": err }))
                        .unwrap_or_default()
                );
            } else {
                eprintln!("cellproof hunt error: {err}");
            }
            ExitCode::from(2)
        }
    }
}
