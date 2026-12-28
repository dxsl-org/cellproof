// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof check`: Project manifest (`cellproof.toml`) & zero-config `.agents/specs/*.spec.toml`
//! suite verification with Merkle-freshness incremental proof caching (`< 1 ms` cache hits).

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use cellproof_core::binary::{
    extract_binary_proof_note, is_compiled_binary_language, TargetTriple,
};
use cellproof_core::pce::{sign_binary_pce_v2, verify_pce_at_exec};
use cellproof_core::receipt::{assurance_code, sha256_hex, unpack_elf_note};
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::adapters::AdapterStatus;
use cellproof_engine::compiler::{
    build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest, CompilerBackend,
    FunctionVerifyTarget,
};
use cellproof_engine::freshness::{load_receipt, verify_receipt_freshness};
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};
use ed25519_dalek::SigningKey;
use serde::{Deserialize, Serialize};

use crate::cmd_binary::resign_macho_adhoc_if_needed;
use crate::cmd_lock::{read_trusted_pubkey, unlock_signing_key, verify_lock_file};
use crate::cmd_scan::infer_language;
use crate::cmd_verify::{execute_verify_with_runner_in_root, load_spec_toml, VerifyCliOpts};

#[derive(Clone, Debug, Default, Deserialize)]
pub struct WorkspaceSection {
    pub name: Option<String>,
    pub require: Option<String>,
    pub lock: Option<PathBuf>,
    pub pubkey: Option<PathBuf>,
    pub receipts_dir: Option<PathBuf>,
    pub strict_spec: Option<bool>,
}

#[derive(Clone, Debug, Deserialize)]
pub struct ManifestTarget {
    pub name: String,
    pub entry: PathBuf,
    pub spec: PathBuf,
    pub language: Option<String>,
    pub function: Option<String>,
    #[serde(default)]
    pub build: bool,
    pub mode: Option<String>,
    #[serde(default)]
    pub targets: Vec<String>,
    pub out_dir: Option<PathBuf>,
    pub receipt: Option<PathBuf>,
    pub require: Option<String>,
}

#[derive(Clone, Debug, Default, Deserialize)]
pub struct CellProofManifest {
    #[serde(default)]
    pub workspace: WorkspaceSection,
    #[serde(default, rename = "target")]
    pub targets: Vec<ManifestTarget>,
}

pub struct CheckCliOpts {
    pub manifest: Option<PathBuf>,
    pub root: PathBuf,
    pub require: Option<String>,
    pub force: bool,
    pub sign: bool,
    pub key: Option<PathBuf>,
    pub passphrase_env: Option<String>,
    pub passphrase_stdin: bool,
    pub allow_partial: bool,
    pub strict_spec: bool,
    pub json: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CheckTargetResult {
    pub name: String,
    pub language: String,
    pub ok: bool,
    pub cached: bool,
    pub assurance_level: String,
    pub receipt_path: String,
    pub artifact_path: Option<String>,
    pub pce_v2_signed: bool,
    pub elapsed_ms: u64,
    pub detail: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CheckSuiteReport {
    pub ok: bool,
    pub workspace_name: Option<String>,
    pub workspace_root: String,
    pub manifest_source: String,
    pub total_targets: usize,
    pub proved_targets: usize,
    pub cached_targets: usize,
    pub failed_targets: usize,
    pub targets: Vec<CheckTargetResult>,
}

fn resolve_under(root: &Path, p: &Path) -> PathBuf {
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        root.join(p)
    }
}

fn auto_discover_targets(root: &Path) -> Result<Vec<ManifestTarget>, String> {
    let specs_dir = root.join(".agents/specs");
    if !specs_dir.is_dir() {
        return Err(format!(
            "no cellproof.toml found and {} does not exist (run `cellproof init`)",
            specs_dir.display()
        ));
    }
    let mut spec_files: Vec<PathBuf> = std::fs::read_dir(&specs_dir)
        .map_err(|e| format!("read_dir {}: {e}", specs_dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.is_file()
                && p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.ends_with(".spec.toml"))
        })
        .collect();
    spec_files.sort();

    let mut targets = Vec::new();
    for sp in spec_files {
        let doc = load_spec_toml(&sp)?;
        let fname = sp
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("target.spec.toml");
        let stem = fname.strip_suffix(".spec.toml").unwrap_or(fname);
        let name = doc.target.clone().unwrap_or_else(|| stem.to_string());

        let entry = if let Some(explicit) = doc.entry.clone() {
            explicit
        } else {
            let exts = ["rs", "zig", "c", "cpp", "py", "ts"];
            let mut found = None;
            for dir in ["src", "."] {
                for ext in exts {
                    let cand = if dir == "." {
                        PathBuf::from(format!("{stem}.{ext}"))
                    } else {
                        PathBuf::from(dir).join(format!("{stem}.{ext}"))
                    };
                    if root.join(&cand).is_file() {
                        found = Some(cand);
                        break;
                    }
                }
                if found.is_some() {
                    break;
                }
            }
            found.ok_or_else(|| {
                format!(
                    "cannot auto-discover entry source for {} (set `entry = \"...\"` in spec or add cellproof.toml)",
                    sp.display()
                )
            })?
        };
        let rel_spec = sp
            .strip_prefix(root)
            .map(Path::to_path_buf)
            .unwrap_or(sp.clone());
        targets.push(ManifestTarget {
            name,
            entry,
            spec: rel_spec,
            language: doc.language,
            function: doc.function,
            build: false,
            mode: None,
            targets: Vec::new(),
            out_dir: None,
            receipt: None,
            require: None,
        });
    }
    if targets.is_empty() {
        return Err(format!(
            "zero *.spec.toml files found under {}",
            specs_dir.display()
        ));
    }
    Ok(targets)
}

fn check_cached_receipt(
    receipt_path: &Path,
    root: &Path,
    req_level: &str,
    allow_partial: bool,
    sign_required: bool,
    trusted_pk: Option<&[u8; 32]>,
) -> Option<(String, Option<String>, bool)> {
    if !receipt_path.is_file() {
        return None;
    }
    let receipt = load_receipt(receipt_path).ok()?;
    verify_receipt_freshness(&receipt, root, Some(req_level), allow_partial).ok()?;
    let mut pce_ok = false;
    if sign_required {
        if let Some(art_rel) = &receipt.artifact_path {
            let art_full = resolve_under(root, Path::new(art_rel));
            let bytes = std::fs::read(&art_full).ok()?;
            let pk = trusted_pk?;
            verify_pce_at_exec(&bytes, &[*pk], Some(req_level), allow_partial).ok()?;
            pce_ok = true;
        }
    }
    Some((receipt.assurance_level, receipt.artifact_path, pce_ok))
}

pub fn execute_check_with_runner(
    runner: &dyn CommandRunner,
    opts: &CheckCliOpts,
    preunlocked_key: Option<&SigningKey>,
) -> Result<CheckSuiteReport, String> {
    let root = &opts.root;
    let manifest_path = opts
        .manifest
        .clone()
        .unwrap_or_else(|| root.join("cellproof.toml"));

    let (manifest, manifest_source) = if manifest_path.is_file() {
        let text = std::fs::read_to_string(&manifest_path)
            .map_err(|e| format!("cannot read {}: {e}", manifest_path.display()))?;
        let parsed: CellProofManifest = toml::from_str(&text)
            .map_err(|e| format!("malformed manifest {}: {e}", manifest_path.display()))?;
        (parsed, manifest_path.to_string_lossy().replace('\\', "/"))
    } else if opts.manifest.is_some() {
        return Err(format!("manifest not found: {}", manifest_path.display()));
    } else {
        let discovered = auto_discover_targets(root)?;
        (
            CellProofManifest {
                workspace: WorkspaceSection::default(),
                targets: discovered,
            },
            String::from("auto-discovered:.agents/specs"),
        )
    };

    let receipts_dir = resolve_under(
        root,
        manifest
            .workspace
            .receipts_dir
            .as_deref()
            .unwrap_or_else(|| Path::new(".agents/receipts")),
    );
    let default_require = opts
        .require
        .clone()
        .or_else(|| manifest.workspace.require.clone())
        .unwrap_or_else(|| String::from("V2"));
    let strict_spec = opts.strict_spec || manifest.workspace.strict_spec.unwrap_or(false);

    // Verify signed spec.lock if configured or present at default location
    let lock_path = manifest
        .workspace
        .lock
        .as_deref()
        .map(|p| resolve_under(root, p))
        .or_else(|| {
            let def = root.join(".agents/specs/spec.lock");
            def.is_file().then_some(def)
        });
    let pubkey_path = manifest
        .workspace
        .pubkey
        .as_deref()
        .map(|p| resolve_under(root, p))
        .or_else(|| {
            let def = root.join(".cellproof/maintainer.pub");
            def.is_file().then_some(def)
        });
    if let Some(lp) = &lock_path {
        verify_lock_file(lp, pubkey_path.as_deref(), None, root)?;
    }

    let owned_key = if opts.sign && preunlocked_key.is_none() {
        Some(unlock_signing_key(
            opts.key.as_deref(),
            opts.passphrase_env.as_deref(),
            opts.passphrase_stdin,
        )?)
    } else {
        None
    };
    let signing_key = preunlocked_key.or(owned_key.as_ref());
    let trusted_pk: Option<[u8; 32]> =
        signing_key
            .map(|sk| sk.verifying_key().to_bytes())
            .or_else(|| {
                pubkey_path
                    .as_deref()
                    .and_then(|p| read_trusted_pubkey(p).ok())
            });

    let mut results = Vec::with_capacity(manifest.targets.len());
    let mut proved_targets = 0usize;
    let mut cached_targets = 0usize;
    let mut failed_targets = 0usize;

    for target in &manifest.targets {
        let t_start = Instant::now();
        let entry_path = resolve_under(root, &target.entry);
        let spec_path = resolve_under(root, &target.spec);
        let receipt_path = target
            .receipt
            .as_deref()
            .map(|p| resolve_under(root, p))
            .unwrap_or_else(|| receipts_dir.join(format!("{}.proof.json", target.name)));
        let receipt_str = receipt_path.to_string_lossy().replace('\\', "/");
        let target_req = target
            .require
            .clone()
            .unwrap_or_else(|| default_require.clone());

        let spec_doc = match load_spec_toml(&spec_path) {
            Ok(d) => d,
            Err(e) => {
                failed_targets += 1;
                results.push(CheckTargetResult {
                    name: target.name.clone(),
                    language: target.language.clone().unwrap_or_else(|| String::from("?")),
                    ok: false,
                    cached: false,
                    assurance_level: String::from("V0"),
                    receipt_path: receipt_str,
                    artifact_path: None,
                    pce_v2_signed: false,
                    elapsed_ms: t_start.elapsed().as_millis() as u64,
                    detail: e,
                });
                continue;
            }
        };

        let lang = target
            .language
            .clone()
            .or_else(|| spec_doc.language.clone())
            .or_else(|| infer_language(&entry_path).map(String::from))
            .unwrap_or_else(|| String::from("unknown"));

        // 1. Incremental Merkle-freshness cache check (< 1 ms)
        if !opts.force {
            if let Some((lvl, art, pce_signed)) = check_cached_receipt(
                &receipt_path,
                root,
                &target_req,
                opts.allow_partial,
                opts.sign && (target.build || !target.targets.is_empty()),
                trusted_pk.as_ref(),
            ) {
                cached_targets += 1;
                proved_targets += 1;
                results.push(CheckTargetResult {
                    name: target.name.clone(),
                    language: lang,
                    ok: true,
                    cached: true,
                    assurance_level: lvl,
                    receipt_path: receipt_str,
                    artifact_path: art,
                    pce_v2_signed: pce_signed,
                    elapsed_ms: t_start.elapsed().as_millis() as u64,
                    detail: String::from("cache hit: Merkle source closure, spec & artifact fresh"),
                });
                continue;
            }
        }

        // 2. Cache miss / stale / --force: run build+B2 or source verification
        let should_build =
            (target.build || !target.targets.is_empty()) && is_compiled_binary_language(&lang);

        if should_build {
            let fns = match spec_doc.resolved_functions(target.function.as_deref()) {
                Ok(f) => f,
                Err(e) => {
                    failed_targets += 1;
                    results.push(CheckTargetResult {
                        name: target.name.clone(),
                        language: lang,
                        ok: false,
                        cached: false,
                        assurance_level: String::from("V0"),
                        receipt_path: receipt_str,
                        artifact_path: None,
                        pce_v2_signed: false,
                        elapsed_ms: t_start.elapsed().as_millis() as u64,
                        detail: e,
                    });
                    continue;
                }
            };
            let mut fn_iter = fns.into_iter();
            let first = fn_iter.next();
            let (contract, param_order, return_type) = match first {
                Some(f) => (
                    Some(ContractSpec {
                        function: f.function,
                        params: f.params,
                        requires_expr: f.requires,
                        ensures_expr: f.ensures,
                    }),
                    f.param_order,
                    f.return_type,
                ),
                None => (None, Vec::new(), String::from("u64")),
            };
            let extra_contracts: Vec<FunctionVerifyTarget> = fn_iter
                .map(|f| FunctionVerifyTarget {
                    contract: ContractSpec {
                        function: f.function,
                        params: f.params,
                        requires_expr: f.requires,
                        ensures_expr: f.ensures,
                    },
                    param_order: f.param_order,
                    return_type: f.return_type,
                })
                .collect();

            let build_targets: Vec<TargetTriple> = if target.targets.is_empty() {
                vec![TargetTriple::host_default()]
            } else {
                let mut ts = Vec::new();
                for s in &target.targets {
                    if let Ok(parsed) = TargetTriple::parse(s) {
                        ts.push(parsed);
                    }
                }
                if ts.is_empty() {
                    ts.push(TargetTriple::host_default());
                }
                ts
            };
            let mode = target
                .mode
                .as_deref()
                .and_then(|m| BuildMode::parse(m).ok())
                .unwrap_or(BuildMode::FastNative);
            let out_dir = target
                .out_dir
                .as_deref()
                .map(|p| resolve_under(root, p))
                .unwrap_or_else(|| root.join("dist").join(&target.name));

            let (mut rep, mut rec_opt) = build_and_verify(
                runner,
                &BuildAndVerifyOpts {
                    build: BuildRequest {
                        language: lang.clone(),
                        entry_path: entry_path.clone(),
                        targets: build_targets,
                        kind: ArtifactKind::Auto,
                        mode,
                        backend: CompilerBackend::Auto,
                        strict_zero_llvm: false,
                        release: mode == BuildMode::MaxOpt,
                        out_dir,
                        limits: RunnerLimits::default(),
                    },
                    contract,
                    param_order,
                    return_type,
                    extra_contracts,
                    spec_path: Some(spec_path.clone()),
                    strict_spec,
                    verify_source: false,
                    source_optional: true,
                    verify_binary: true,
                    embed_cprf: true,
                    project_root: root.to_path_buf(),
                },
            );

            let mut pce_signed = false;
            if rep.ok {
                if let Some(sk) = signing_key {
                    for art in &mut rep.artifacts {
                        let art_p = PathBuf::from(&art.artifact_path);
                        if let Ok(bytes) = std::fs::read(&art_p) {
                            if let Some(note_v1) = extract_binary_proof_note(&bytes) {
                                if let Ok(summary) = unpack_elf_note(&note_v1) {
                                    match sign_binary_pce_v2(&bytes, &summary, sk) {
                                        Ok(signed) => {
                                            if std::fs::write(&art_p, &signed).is_ok() {
                                                resign_macho_adhoc_if_needed(&art_p, &signed);
                                                let sha = sha256_hex(&signed);
                                                art.artifact_sha256 = sha.clone();
                                                if let Some(ref mut rec) = rec_opt {
                                                    if rec.artifact_path.as_deref()
                                                        == Some(art.artifact_path.as_str())
                                                    {
                                                        rec.artifact_sha256 = Some(sha);
                                                    }
                                                }
                                                pce_signed = true;
                                            }
                                        }
                                        Err(e) => {
                                            rep.ok = false;
                                            rep.errors.push(format!("CPRF v2 sign failed: {e}"));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            let level = rep
                .artifacts
                .first()
                .map(|a| a.binary_assurance.clone())
                .unwrap_or_else(|| String::from("V0"));
            let req_ok =
                assurance_code(&level).unwrap_or(0) >= assurance_code(&target_req).unwrap_or(0);
            let ok = rep.ok && req_ok;

            if ok {
                if let Some(ref rec) = rec_opt {
                    if let Ok(pretty) = rec.to_pretty_json() {
                        if let Some(p) = receipt_path.parent() {
                            let _ = std::fs::create_dir_all(p);
                        }
                        let _ = std::fs::write(&receipt_path, pretty);
                    }
                }
                proved_targets += 1;
            } else {
                failed_targets += 1;
            }
            let detail = if ok {
                format!(
                    "built & verified {} artifact(s) ({level})",
                    rep.artifacts.len()
                )
            } else if !rep.errors.is_empty() {
                rep.errors.join("; ")
            } else {
                format!("InsufficientAssurance: {level} < required {target_req}")
            };
            results.push(CheckTargetResult {
                name: target.name.clone(),
                language: lang,
                ok,
                cached: false,
                assurance_level: level,
                receipt_path: receipt_str,
                artifact_path: rep.artifacts.first().map(|a| a.artifact_path.clone()),
                pce_v2_signed: pce_signed,
                elapsed_ms: t_start.elapsed().as_millis() as u64,
                detail,
            });
        } else {
            let vopts = VerifyCliOpts {
                entry: entry_path,
                spec: spec_path,
                binary: None,
                residuals: None,
                manual_lean: None,
                lock: None,
                pubkey: None,
                lang: Some(lang.clone()),
                function: target.function.clone(),
                runner: String::from("local"),
                strict_spec,
                allow_partial: opts.allow_partial,
                out: Some(receipt_path.clone()),
                json: true,
            };
            match execute_verify_with_runner_in_root(runner, &vopts, root) {
                Ok(res) => {
                    let admitted = res.status == AdapterStatus::Proved
                        || (res.status == AdapterStatus::PartialVerified && opts.allow_partial);
                    let req_ok = assurance_code(&res.assurance_level).unwrap_or(0)
                        >= assurance_code(&target_req).unwrap_or(0);
                    let ok = admitted && req_ok;
                    if ok {
                        proved_targets += 1;
                    } else {
                        failed_targets += 1;
                    }
                    let detail = if ok {
                        format!(
                            "verified via {} ({}, {} obligation(s))",
                            res.verifier_tool,
                            res.assurance_level,
                            res.obligations.len()
                        )
                    } else if !admitted {
                        format!("{:?}: {}", res.status, res.raw_output)
                    } else {
                        format!(
                            "InsufficientAssurance: {} < required {target_req}",
                            res.assurance_level
                        )
                    };
                    results.push(CheckTargetResult {
                        name: target.name.clone(),
                        language: lang,
                        ok,
                        cached: false,
                        assurance_level: res.assurance_level,
                        receipt_path: receipt_str,
                        artifact_path: res.artifact_path,
                        pce_v2_signed: false,
                        elapsed_ms: t_start.elapsed().as_millis() as u64,
                        detail,
                    });
                }
                Err(e) => {
                    failed_targets += 1;
                    results.push(CheckTargetResult {
                        name: target.name.clone(),
                        language: lang,
                        ok: false,
                        cached: false,
                        assurance_level: String::from("V0"),
                        receipt_path: receipt_str,
                        artifact_path: None,
                        pce_v2_signed: false,
                        elapsed_ms: t_start.elapsed().as_millis() as u64,
                        detail: e,
                    });
                }
            }
        }
    }

    Ok(CheckSuiteReport {
        ok: failed_targets == 0 && !results.is_empty(),
        workspace_name: manifest.workspace.name,
        workspace_root: root.to_string_lossy().replace('\\', "/"),
        manifest_source,
        total_targets: results.len(),
        proved_targets,
        cached_targets,
        failed_targets,
        targets: results,
    })
}

pub fn run_check(opts: CheckCliOpts) -> ExitCode {
    let runner = LocalSandboxedRunner::new();
    match execute_check_with_runner(&runner, &opts, None) {
        Ok(rep) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!(
                    "cellproof check: ok={} total={} proved={} cached={} failed={}",
                    rep.ok,
                    rep.total_targets,
                    rep.proved_targets,
                    rep.cached_targets,
                    rep.failed_targets
                );
                for t in &rep.targets {
                    println!(
                        "  [{:<4}] {:<18} {:<10} {:<4} {:<7} ({} ms) {}",
                        if t.ok { "OK" } else { "FAIL" },
                        t.name,
                        t.language,
                        t.assurance_level,
                        if t.cached { "cached" } else { "fresh" },
                        t.elapsed_ms,
                        t.detail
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
                eprintln!("cellproof check: {err}");
            }
            ExitCode::from(1)
        }
    }
}
