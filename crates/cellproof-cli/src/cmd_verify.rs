// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof verify`: runs the full Tier-2 verification pipeline with optional signed
//! `spec.lock` enforcement, `WeakSpec` gate, and `ProofReceipt` emission.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use cellproof_core::binary::{is_compiled_binary_language, looks_like_binary};
use cellproof_core::receipt::ProofReceipt;
use cellproof_core::subsets::{extract_function_param_order, extract_toml_params_key_order};
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::adapters::{
    AdapterRegistry, AdapterStatus, AdapterVerifyResult, VerifyRequestContext,
};
use cellproof_engine::binary_verify::verify_binary_b2_smt;
use cellproof_engine::freshness::{compute_closure_digest, discover_source_closure, sha256_file};
use cellproof_engine::manual_fallback::verify_with_manual_fallback;
use cellproof_engine::runner::container::ContainerRunner;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::wsl::WslRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};
use serde::Deserialize;

use crate::cmd_lock::verify_lock_file;
use crate::cmd_scan::infer_language;

#[derive(Deserialize)]
pub struct SpecTomlDoc {
    pub target: Option<String>,
    pub language: Option<String>,
    pub function: Option<String>,
    #[serde(default = "default_ret_ty")]
    pub return_type: String,
    #[serde(default = "default_true")]
    pub requires: String,
    #[serde(default = "default_true")]
    pub ensures: String,
    #[serde(default)]
    pub params: BTreeMap<String, String>,
    #[serde(default)]
    pub param_order: Vec<String>,
    pub lean_model: Option<PathBuf>,
    pub theorem: Option<String>,
    #[serde(default)]
    pub theorems: Vec<String>,
    pub manual_lean: Option<PathBuf>,
    pub residuals: Option<PathBuf>,
    pub v4_spec: Option<PathBuf>,
    pub v4_spec_sha256: Option<String>,
    pub v4_proof: Option<PathBuf>,
    #[serde(default = "default_unwind")]
    pub unwind: u32,
}

fn default_ret_ty() -> String {
    String::from("u64")
}
fn default_true() -> String {
    String::from("true")
}
fn default_unwind() -> u32 {
    16
}

pub fn load_spec_toml(path: &Path) -> Result<SpecTomlDoc, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read spec {}: {e}", path.display()))?;
    let mut doc: SpecTomlDoc = toml::from_str(&text)
        .map_err(|e| format!("malformed spec TOML {}: {e}", path.display()))?;
    if doc.param_order.is_empty() && !doc.params.is_empty() {
        doc.param_order = extract_toml_params_key_order(&text);
    }
    Ok(doc)
}

fn resolve_companion_path(raw: Option<PathBuf>, spec_path: &Path) -> Option<PathBuf> {
    let p = raw?;
    if p.is_absolute() || p.exists() {
        return Some(p);
    }
    if let Some(parent) = spec_path.parent() {
        let joined = parent.join(&p);
        if joined.exists() {
            return Some(joined);
        }
    }
    Some(p)
}

pub struct VerifyCliOpts {
    pub entry: PathBuf,
    pub spec: PathBuf,
    pub binary: Option<PathBuf>,
    pub residuals: Option<PathBuf>,
    pub manual_lean: Option<PathBuf>,
    pub lock: Option<PathBuf>,
    pub pubkey: Option<PathBuf>,
    pub lang: Option<String>,
    pub function: Option<String>,
    pub runner: String,
    pub strict_spec: bool,
    pub allow_partial: bool,
    pub out: Option<PathBuf>,
    pub json: bool,
}

pub fn execute_verify(opts: &VerifyCliOpts) -> Result<AdapterVerifyResult, String> {
    let runner: Box<dyn CommandRunner> = match opts.runner.to_ascii_lowercase().as_str() {
        "local" => Box::new(LocalSandboxedRunner::new()),
        "wsl" => Box::new(WslRunner::new(None)),
        "docker" => Box::new(ContainerRunner::new(
            "docker",
            "cellproof-toolchains:latest",
        )),
        other => {
            return Err(format!(
                "unknown runner '{other}' (expected local|wsl|docker)"
            ))
        }
    };
    execute_verify_with_runner(runner.as_ref(), opts)
}

pub fn execute_verify_with_runner(
    runner: &dyn CommandRunner,
    opts: &VerifyCliOpts,
) -> Result<AdapterVerifyResult, String> {
    if let Some(lock_path) = &opts.lock {
        verify_lock_file(lock_path, opts.pubkey.as_deref(), None, Path::new("."))?;
    }
    let spec_doc = load_spec_toml(&opts.spec)?;
    let entry_is_binary = std::fs::read(&opts.entry)
        .map(|b| looks_like_binary(&b))
        .unwrap_or(false);
    let lang = opts
        .lang
        .clone()
        .or_else(|| {
            if entry_is_binary {
                if spec_doc.v4_spec.is_some() {
                    Some(String::from("x86-elf-v4"))
                } else {
                    Some(String::from("binary"))
                }
            } else {
                None
            }
        })
        .or(spec_doc.language)
        .or_else(|| infer_language(&opts.entry).map(String::from))
        .ok_or_else(|| format!("cannot determine language for {}", opts.entry.display()))?;
    if opts.binary.is_some() && !entry_is_binary && !is_compiled_binary_language(&lang) {
        return Err(format!(
            "SourceOnlyLanguage: '--binary' is not supported for '{lang}' (binary verification applies only to rust, zig, c, cpp)"
        ));
    }
    let fn_name = opts
        .function
        .clone()
        .or(spec_doc.function)
        .or(spec_doc.target.clone())
        .unwrap_or_else(|| String::from("main"));

    let mut effective_param_order = spec_doc.param_order.clone();
    if !entry_is_binary && opts.entry.is_file() {
        if let Ok(src_text) = std::fs::read_to_string(&opts.entry) {
            let src_order = extract_function_param_order(&src_text, &lang, &fn_name);
            if !src_order.is_empty() {
                effective_param_order = src_order;
            }
        }
    }

    let contract = ContractSpec {
        function: fn_name.clone(),
        params: spec_doc.params,
        requires_expr: spec_doc.requires,
        ensures_expr: spec_doc.ensures,
    };

    let ctx = VerifyRequestContext {
        language: lang.clone(),
        entry_file: opts.entry.clone(),
        function_name: fn_name.clone(),
        contract: contract.clone(),
        param_order: effective_param_order.clone(),
        return_type: spec_doc.return_type.clone(),
        strict_spec: opts.strict_spec,
        unwind: spec_doc.unwind,
        lean_model_path: spec_doc.lean_model,
        theorem_name: spec_doc.theorem.clone(),
        v4_spec_path: spec_doc.v4_spec,
        v4_spec_sha256: spec_doc.v4_spec_sha256,
        v4_proof_path: spec_doc.v4_proof,
        x86_lean_pkg_dir: None,
        binary_artifact: opts.binary.clone(),
        limits: RunnerLimits::default(),
    };

    let mut res = AdapterRegistry::verify(runner, &ctx);

    // Wire `manual_fallback` (`residuals.toml` + `.manual.lean`) when SubsetRefused + --allow-partial.
    if res.status == AdapterStatus::SubsetRefused && opts.allow_partial {
        let residuals_path = resolve_companion_path(
            opts.residuals.clone().or(spec_doc.residuals.clone()),
            &opts.spec,
        );
        let manual_lean_path = resolve_companion_path(
            opts.manual_lean.clone().or(spec_doc.manual_lean.clone()),
            &opts.spec,
        );
        if residuals_path.is_some() || manual_lean_path.is_some() {
            let mut theorem_list: Vec<String> = spec_doc.theorems.clone();
            if theorem_list.is_empty() {
                if let Some(th) = spec_doc.theorem.clone() {
                    theorem_list.push(th);
                }
            }
            let theorem_refs: Vec<&str> = theorem_list.iter().map(String::as_str).collect();
            let root = Path::new(".");
            let fb = verify_with_manual_fallback(
                runner,
                root,
                &opts.entry,
                &lang,
                &opts.spec,
                &contract,
                manual_lean_path.as_deref(),
                &theorem_refs,
                residuals_path.as_deref(),
                &ctx.limits,
            );
            if fb.status == "PartialVerified" {
                if let Some(receipt) = fb.receipt {
                    if let Some(out_path) = &opts.out {
                        receipt.validate_invariants().map_err(|e| e.to_string())?;
                        let pretty = receipt.to_pretty_json().map_err(|e| e.to_string())?;
                        if let Some(p) = out_path.parent() {
                            if !p.as_os_str().is_empty() {
                                let _ = std::fs::create_dir_all(p);
                            }
                        }
                        std::fs::write(out_path, pretty)
                            .map_err(|e| format!("write receipt: {e}"))?;
                    }
                    return Ok(AdapterVerifyResult {
                        status: AdapterStatus::PartialVerified,
                        assurance_level: String::from("PartialVerified"),
                        obligations: receipt.obligations,
                        counterexamples: Vec::new(),
                        subset_findings: AdapterVerifyResult::format_subset_findings(
                            &fb.subset_findings,
                        ),
                        verifier_tool: receipt.verifier_tool,
                        verifier_version: receipt.verifier_version,
                        artifact_path: receipt.artifact_path,
                        artifact_sha256: receipt.artifact_sha256,
                        raw_output: fb.message,
                        weak_spec_warning: None,
                    });
                }
            } else {
                res.raw_output = format!(
                    "{}\nmanual_fallback ({}): {}",
                    res.raw_output, fb.status, fb.message
                );
            }
        }
    }

    if let Some(bin_path) = &opts.binary {
        if res.status == AdapterStatus::Proved {
            let bin_res = verify_binary_b2_smt(
                runner,
                bin_path,
                &contract,
                &effective_param_order,
                &spec_doc.return_type,
                opts.strict_spec,
                None,
                &ctx.limits,
            );
            if bin_res.status != AdapterStatus::Proved {
                return Ok(bin_res);
            }
            for ob in bin_res.obligations {
                if !res
                    .obligations
                    .iter()
                    .any(|existing| existing.obligation_id == ob.obligation_id)
                {
                    res.obligations.push(ob);
                }
            }
            if bin_res.assurance_level == "V3" && res.assurance_level != "V4" {
                res.assurance_level = String::from("V3");
            }
            res.artifact_path = bin_res.artifact_path;
            res.artifact_sha256 = bin_res.artifact_sha256;
        }
    }

    if let Some(out_path) = &opts.out {
        if res.status == AdapterStatus::Proved
            || (res.status == AdapterStatus::PartialVerified && opts.allow_partial)
        {
            let root = Path::new(".");
            let closure_files = discover_source_closure(&opts.entry).map_err(|e| e.to_string())?;
            let (file_map, closure) =
                compute_closure_digest(root, &closure_files).map_err(|e| e.to_string())?;
            let spec_sha = sha256_file(&opts.spec).map_err(|e| e.to_string())?;
            let proved_count = res
                .obligations
                .iter()
                .filter(|o| o.status == "Proved")
                .count();
            let total_count = res.obligations.len();
            let ratio = if total_count == 0 {
                0.0
            } else {
                ((proved_count as f64 / total_count as f64) * 1_000_000.0).round() / 1_000_000.0
            };
            let receipt = ProofReceipt {
                anticheat_passed: true,
                artifact_path: res.artifact_path.clone(),
                artifact_sha256: res.artifact_sha256.clone(),
                assurance_level: res.assurance_level.clone(),
                language: lang.to_ascii_lowercase(),
                obligations: res.obligations.clone(),
                proved_count,
                residual_assumptions: Vec::new(),
                schema_version: 1,
                smt_seed: ctx.limits.smt_seed,
                source_closure_sha256: closure,
                source_files: file_map,
                spec_path: opts.spec.to_string_lossy().replace('\\', "/"),
                spec_sha256: spec_sha,
                target_name: spec_doc.target.unwrap_or(fn_name),
                total_count,
                vacuity_passed: true,
                verified_ratio: ratio,
                verifier_tool: res.verifier_tool.clone(),
                verifier_version: res.verifier_version.clone(),
            };
            receipt.validate_invariants().map_err(|e| e.to_string())?;
            let pretty = receipt.to_pretty_json().map_err(|e| e.to_string())?;
            if let Some(p) = out_path.parent() {
                if !p.as_os_str().is_empty() {
                    let _ = std::fs::create_dir_all(p);
                }
            }
            std::fs::write(out_path, pretty).map_err(|e| format!("write receipt: {e}"))?;
        }
    }

    Ok(res)
}

pub fn run_verify(opts: VerifyCliOpts) -> ExitCode {
    match execute_verify(&opts) {
        Ok(res) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&res).unwrap());
            } else {
                println!(
                    "verdict={:?} assurance={} tool={} obligations={}",
                    res.status,
                    res.assurance_level,
                    res.verifier_tool,
                    res.obligations.len()
                );
                if let Some(w) = &res.weak_spec_warning {
                    eprintln!("WARNING: {w}");
                }
                for cex in &res.counterexamples {
                    eprintln!(
                        "COUNTEREXAMPLE {}:{} ({}): {} inputs={:?}",
                        cex.file, cex.line, cex.function, cex.property_violated, cex.inputs
                    );
                }
            }
            let admitted = res.status == AdapterStatus::Proved
                || (res.status == AdapterStatus::PartialVerified && opts.allow_partial);
            if admitted {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(err) => {
            if opts.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "status": "SecurityRefused",
                        "error": err,
                    }))
                    .unwrap()
                );
            } else {
                eprintln!("cellproof verify: {err}");
            }
            ExitCode::from(1)
        }
    }
}
