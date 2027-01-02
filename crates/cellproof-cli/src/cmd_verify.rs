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
use cellproof_engine::adapters::x86_elf_v4::X86ElfLeanV4Adapter;
use cellproof_engine::adapters::{
    AdapterRegistry, AdapterStatus, AdapterVerifyResult, CalleeContractSummary, VerifierAdapter,
    VerifyRequestContext,
};
use cellproof_engine::binary_verify::verify_binary_b2_smt_with_callees;
use cellproof_engine::freshness::{compute_closure_digest, discover_source_closure, sha256_file};
use cellproof_engine::manual_fallback::verify_with_manual_fallback;
use cellproof_engine::runner::container::ContainerRunner;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::wsl::WslRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};
use serde::Deserialize;

use crate::cmd_lock::enforce_workspace_lock_policy;
use crate::cmd_scan::infer_language;

#[derive(Clone, Debug, Deserialize)]
pub struct SpecFunctionDoc {
    pub function: String,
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
    pub v4_spec: Option<PathBuf>,
    pub v4_spec_sha256: Option<String>,
    pub v4_proof: Option<PathBuf>,
    #[serde(default)]
    pub v4_auto: bool,
    #[serde(default = "default_unwind")]
    pub unwind: u32,
}

#[derive(Clone, Debug, Deserialize)]
pub struct SpecTomlDoc {
    pub target: Option<String>,
    pub language: Option<String>,
    pub entry: Option<PathBuf>,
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
    #[serde(default)]
    pub v4_auto: bool,
    #[serde(default = "default_unwind")]
    pub unwind: u32,
    #[serde(default)]
    pub functions: Vec<SpecFunctionDoc>,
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

fn extract_inline_table_keys(line: &str) -> Vec<String> {
    let mut keys = Vec::new();
    let Some(lb) = line.find('{') else {
        return keys;
    };
    let Some(rb) = line.rfind('}') else {
        return keys;
    };
    if rb <= lb {
        return keys;
    }
    for part in line[lb + 1..rb].split(',') {
        if let Some((k, _)) = part.split_once('=') {
            let trimmed = k.trim().trim_matches('"').trim_matches('\'');
            if !trimmed.is_empty() {
                keys.push(trimmed.to_string());
            }
        }
    }
    keys
}

/// Extract declaration-order parameter keys for each `[[functions]]` entry in a multi-function `.spec.toml`.
fn extract_multi_fn_param_orders(raw_toml: &str) -> Vec<Vec<String>> {
    let mut out: Vec<Vec<String>> = Vec::new();
    let mut in_fn = false;
    let mut in_fn_params = false;
    for raw in raw_toml.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.is_empty() {
            continue;
        }
        if line == "[[functions]]" {
            out.push(Vec::new());
            in_fn = true;
            in_fn_params = false;
            continue;
        }
        if line.starts_with('[') {
            in_fn_params = in_fn && line == "[functions.params]";
            if line.starts_with("[[") && line != "[[functions]]" {
                in_fn = false;
            }
            continue;
        }
        if in_fn && !in_fn_params && line.starts_with("params") && line.contains('{') {
            if let Some(last) = out.last_mut() {
                *last = extract_inline_table_keys(line);
            }
            continue;
        }
        if in_fn_params {
            if let Some((k, _)) = line.split_once('=') {
                let key = k.trim().trim_matches('"').trim_matches('\'');
                if !key.is_empty() {
                    if let Some(last) = out.last_mut() {
                        if !last.iter().any(|x| x == key) {
                            last.push(key.to_string());
                        }
                    }
                }
            }
        }
    }
    out
}

impl SpecTomlDoc {
    /// Resolve all functions declared in this `.spec.toml` (`[[functions]]` if present,
    /// otherwise the single top-level contract), optionally filtering by `--fn <name>`.
    pub fn resolved_functions(
        &self,
        fn_override: Option<&str>,
    ) -> Result<Vec<SpecFunctionDoc>, String> {
        if !self.functions.is_empty() {
            if let Some(wanted) = fn_override {
                let found: Vec<SpecFunctionDoc> = self
                    .functions
                    .iter()
                    .filter(|f| f.function == wanted)
                    .cloned()
                    .collect();
                if found.is_empty() {
                    return Err(format!(
                        "function '{wanted}' not found in [[functions]] of spec"
                    ));
                }
                return Ok(found);
            }
            return Ok(self.functions.clone());
        }
        let fn_name = fn_override
            .map(String::from)
            .or_else(|| self.function.clone())
            .or_else(|| self.target.clone())
            .unwrap_or_else(|| String::from("main"));
        Ok(vec![SpecFunctionDoc {
            function: fn_name,
            return_type: self.return_type.clone(),
            requires: self.requires.clone(),
            ensures: self.ensures.clone(),
            params: self.params.clone(),
            param_order: self.param_order.clone(),
            lean_model: self.lean_model.clone(),
            theorem: self.theorem.clone(),
            theorems: self.theorems.clone(),
            v4_spec: self.v4_spec.clone(),
            v4_spec_sha256: self.v4_spec_sha256.clone(),
            v4_proof: self.v4_proof.clone(),
            v4_auto: self.v4_auto,
            unwind: self.unwind,
        }])
    }
}

pub fn load_spec_toml(path: &Path) -> Result<SpecTomlDoc, String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("cannot read spec {}: {e}", path.display()))?;
    let mut doc: SpecTomlDoc = toml::from_str(&text)
        .map_err(|e| format!("malformed spec TOML {}: {e}", path.display()))?;
    if doc.param_order.is_empty() && !doc.params.is_empty() {
        doc.param_order = extract_toml_params_key_order(&text);
    }
    if !doc.functions.is_empty() {
        let per_fn_orders = extract_multi_fn_param_orders(&text);
        for (idx, f) in doc.functions.iter_mut().enumerate() {
            if f.param_order.is_empty() {
                if let Some(ord) = per_fn_orders.get(idx) {
                    f.param_order = ord.clone();
                }
            }
        }
    }
    Ok(doc)
}

fn map_known_receipt_lang(raw: &str) -> Option<&'static str> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "rust" | "rs" | "rust-kani" | "kani" => Some("rust"),
        "c" => Some("c"),
        "cpp" | "c++" => Some("cpp"),
        "zig" => Some("zig"),
        "python" | "py" => Some("python"),
        "lean4" | "lean" => Some("lean4"),
        "typescript" | "ts" => Some("typescript"),
        "binary" => Some("binary"),
        _ => None,
    }
}

fn canonical_receipt_language(dispatch_lang: &str, spec_lang: Option<&str>) -> String {
    if let Some(known) = map_known_receipt_lang(dispatch_lang) {
        if known != "binary" {
            return String::from(known);
        }
    }
    if let Some(sl) = spec_lang.and_then(map_known_receipt_lang) {
        return String::from(sl);
    }
    match dispatch_lang.trim().to_ascii_lowercase().as_str() {
        "x86-elf-v4" | "arm64-v4" | "riscv64-elf-v4" | "v4" => String::from("lean4"),
        "binary" | "bin" | "pe64" | "macho64" | "elf64" | "elf64-b2" => String::from("binary"),
        other => other.to_string(),
    }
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
    pub v4_auto: bool,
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
    execute_verify_with_runner_in_root(runner, opts, Path::new("."))
}

pub fn execute_verify_with_runner_in_root(
    runner: &dyn CommandRunner,
    opts: &VerifyCliOpts,
    root: &Path,
) -> Result<AdapterVerifyResult, String> {
    enforce_workspace_lock_policy(
        root,
        opts.lock.as_deref(),
        opts.pubkey.as_deref(),
        None,
        None,
        &[opts.spec.as_path()],
    )?;
    let spec_doc = load_spec_toml(&opts.spec)?;
    let entry_is_binary = std::fs::read(&opts.entry)
        .map(|b| looks_like_binary(&b))
        .unwrap_or(false);
    let effective_v4_auto = opts.v4_auto || spec_doc.v4_auto;
    let lang = opts
        .lang
        .clone()
        .or_else(|| {
            if entry_is_binary {
                if spec_doc.v4_spec.is_some() || effective_v4_auto {
                    Some(String::from("x86-elf-v4"))
                } else {
                    Some(String::from("binary"))
                }
            } else {
                None
            }
        })
        .or_else(|| spec_doc.language.clone())
        .or_else(|| infer_language(&opts.entry).map(String::from))
        .ok_or_else(|| format!("cannot determine language for {}", opts.entry.display()))?;
    if opts.binary.is_some() && !entry_is_binary && !is_compiled_binary_language(&lang) {
        return Err(format!(
            "SourceOnlyLanguage: '--binary' is not supported for '{lang}' (binary verification applies only to rust, zig, c, cpp)"
        ));
    }
    let resolved_fns = spec_doc.resolved_functions(opts.function.as_deref())?;
    let primary_fn_name = resolved_fns
        .first()
        .map(|f| f.function.clone())
        .unwrap_or_else(|| String::from("main"));

    let mut aggregate_obligations = Vec::new();
    let mut min_rank = u8::MAX;
    let mut last_tool = String::from("cellproof");
    let mut last_ver = String::from(env!("CARGO_PKG_VERSION"));
    let mut last_raw = String::new();
    let mut last_weak: Option<String> = None;
    let mut artifact_path: Option<String> = None;
    let mut artifact_sha256: Option<String> = None;
    let mut final_status = AdapterStatus::Proved;

    let src_text_opt = (!entry_is_binary && opts.entry.is_file())
        .then(|| std::fs::read_to_string(&opts.entry).ok())
        .flatten();

    let all_summaries: BTreeMap<String, CalleeContractSummary> = resolved_fns
        .iter()
        .map(|fspec| {
            let mut po = fspec.param_order.clone();
            if let Some(src_text) = &src_text_opt {
                let src_order = extract_function_param_order(src_text, &lang, &fspec.function);
                if !src_order.is_empty() {
                    po = src_order;
                }
            }
            (
                fspec.function.clone(),
                CalleeContractSummary {
                    contract: ContractSpec {
                        function: fspec.function.clone(),
                        params: fspec.params.clone(),
                        requires_expr: fspec.requires.clone(),
                        ensures_expr: fspec.ensures.clone(),
                    },
                    param_order: po,
                    return_type: fspec.return_type.clone(),
                },
            )
        })
        .collect();

    for fspec in &resolved_fns {
        let mut effective_param_order = fspec.param_order.clone();
        if let Some(src_text) = &src_text_opt {
            let src_order = extract_function_param_order(src_text, &lang, &fspec.function);
            if !src_order.is_empty() {
                effective_param_order = src_order;
            }
        }

        let contract = ContractSpec {
            function: fspec.function.clone(),
            params: fspec.params.clone(),
            requires_expr: fspec.requires.clone(),
            ensures_expr: fspec.ensures.clone(),
        };

        let mut sibs = all_summaries.clone();
        sibs.remove(&fspec.function);
        let fn_v4_auto = effective_v4_auto || fspec.v4_auto;
        let ctx = VerifyRequestContext {
            language: lang.clone(),
            entry_file: opts.entry.clone(),
            function_name: fspec.function.clone(),
            contract: contract.clone(),
            param_order: effective_param_order.clone(),
            return_type: fspec.return_type.clone(),
            strict_spec: opts.strict_spec,
            unwind: fspec.unwind,
            lean_model_path: fspec.lean_model.clone(),
            theorem_name: fspec.theorem.clone(),
            v4_spec_path: fspec.v4_spec.clone(),
            v4_spec_sha256: fspec.v4_spec_sha256.clone(),
            v4_proof_path: fspec.v4_proof.clone(),
            v4_auto: fn_v4_auto,
            x86_lean_pkg_dir: None,
            binary_artifact: opts.binary.clone(),
            callee_contracts: sibs,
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
                let mut theorem_list: Vec<String> = fspec.theorems.clone();
                if theorem_list.is_empty() {
                    if let Some(th) = fspec.theorem.clone() {
                        theorem_list.push(th);
                    }
                }
                let theorem_refs: Vec<&str> = theorem_list.iter().map(String::as_str).collect();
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
                let bin_res = if fn_v4_auto {
                    let mut v4_ctx = ctx.clone();
                    v4_ctx.language = String::from("x86-elf-v4");
                    v4_ctx.entry_file = bin_path.clone();
                    v4_ctx.v4_auto = true;
                    X86ElfLeanV4Adapter.verify(runner, &v4_ctx)
                } else {
                    verify_binary_b2_smt_with_callees(
                        runner,
                        bin_path,
                        &contract,
                        &effective_param_order,
                        &fspec.return_type,
                        opts.strict_spec,
                        None,
                        &ctx.limits,
                        &ctx.callee_contracts,
                    )
                };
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
                res.assurance_level = bin_res.assurance_level;
                res.artifact_path = bin_res.artifact_path;
                res.artifact_sha256 = bin_res.artifact_sha256;
            }
        }

        if res.status != AdapterStatus::Proved {
            return Ok(res);
        }

        let r = cellproof_core::receipt::assurance_code(&res.assurance_level).unwrap_or(2);
        min_rank = min_rank.min(r);
        last_tool = res.verifier_tool;
        last_ver = res.verifier_version;
        last_raw = res.raw_output;
        if res.weak_spec_warning.is_some() {
            last_weak = res.weak_spec_warning;
        }
        if res.artifact_path.is_some() {
            artifact_path = res.artifact_path;
            artifact_sha256 = res.artifact_sha256;
        }
        for ob in res.obligations {
            if !aggregate_obligations
                .iter()
                .any(|e: &cellproof_core::receipt::ObligationRecord| {
                    e.obligation_id == ob.obligation_id
                })
            {
                aggregate_obligations.push(ob);
            }
        }
        final_status = AdapterStatus::Proved;
    }

    let res = AdapterVerifyResult {
        status: final_status,
        assurance_level: String::from(
            cellproof_core::receipt::assurance_from_code(min_rank).unwrap_or("V2"),
        ),
        obligations: aggregate_obligations,
        counterexamples: Vec::new(),
        subset_findings: Vec::new(),
        verifier_tool: last_tool,
        verifier_version: last_ver,
        artifact_path,
        artifact_sha256,
        raw_output: last_raw,
        weak_spec_warning: last_weak,
    };

    if let Some(out_path) = &opts.out {
        if res.status == AdapterStatus::Proved
            || (res.status == AdapterStatus::PartialVerified && opts.allow_partial)
        {
            let closure_files = discover_source_closure(&opts.entry).map_err(|e| e.to_string())?;
            let (file_map, closure) =
                compute_closure_digest(root, &closure_files).map_err(|e| e.to_string())?;
            let spec_sha = sha256_file(&opts.spec).map_err(|e| e.to_string())?;
            let spec_rel = opts
                .spec
                .strip_prefix(root)
                .unwrap_or(&opts.spec)
                .to_string_lossy()
                .replace('\\', "/");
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
            let receipt_language = canonical_receipt_language(&lang, spec_doc.language.as_deref());
            let receipt = ProofReceipt {
                anticheat_passed: true,
                artifact_path: res.artifact_path.clone(),
                artifact_sha256: res.artifact_sha256.clone(),
                assurance_level: res.assurance_level.clone(),
                language: receipt_language,
                obligations: res.obligations.clone(),
                proved_count,
                residual_assumptions: Vec::new(),
                schema_version: 1,
                smt_seed: RunnerLimits::default().smt_seed,
                source_closure_sha256: closure,
                source_files: file_map,
                spec_path: spec_rel,
                spec_sha256: spec_sha,
                target_name: spec_doc.target.unwrap_or(primary_fn_name),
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
