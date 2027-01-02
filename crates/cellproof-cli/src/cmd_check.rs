// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof check`: Project manifest (`cellproof.toml`) & zero-config `.agents/specs/*.spec.toml`
//! suite verification with Merkle-freshness incremental proof caching (`< 1 ms` cache hits).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

use cellproof_core::binary::{
    extract_binary_proof_note, is_compiled_binary_language, TargetTriple,
};
use cellproof_core::pce::{sign_binary_pce_v2, verify_pce_at_exec_with_revocation};
use cellproof_core::receipt::{assurance_code, sha256_hex, unpack_elf_note};
use cellproof_core::subsets::extract_function_param_order;
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::adapters::AdapterStatus;
use cellproof_engine::compiler::{
    build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest, CompilerBackend,
    FunctionVerifyTarget,
};
use cellproof_engine::freshness::{
    discover_source_closure, load_receipt, sha256_file, verify_receipt_freshness,
};
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};
use ed25519_dalek::SigningKey;
use serde::{Deserialize, Serialize};

use crate::cmd_binary::resign_macho_adhoc_if_needed;
use crate::cmd_lock::{
    ensure_specs_pinned_in_lock, read_revoked_pubkeys, read_trusted_pubkeys, unlock_signing_key,
    verify_lock_file_with_policy,
};
use crate::cmd_scan::infer_language;
use crate::cmd_verify::{
    execute_verify_with_runner_in_root, load_spec_toml, SpecTomlDoc, VerifyCliOpts,
};

#[derive(Clone, Debug, Default, Deserialize)]
pub struct WorkspaceSection {
    pub name: Option<String>,
    pub require: Option<String>,
    pub lock: Option<PathBuf>,
    pub pubkey: Option<PathBuf>,
    pub revoked: Option<PathBuf>,
    pub threshold: Option<usize>,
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
    #[serde(default)]
    pub v4_auto: bool,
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
    pub changed: bool,
    pub base: Option<String>,
    pub cache_dir: Option<PathBuf>,
    pub jobs: Option<usize>,
    pub format: String,
    pub watch: bool,
    pub poll_ms: u64,
    pub max_cycles: Option<usize>,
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

fn normalize_cmp_path(p: &Path) -> PathBuf {
    p.canonicalize().unwrap_or_else(|_| {
        let mut out = PathBuf::new();
        for comp in p.components() {
            match comp {
                std::path::Component::CurDir => {}
                std::path::Component::ParentDir => {
                    out.pop();
                }
                other => out.push(other.as_os_str()),
            }
        }
        out
    })
}

fn resolve_effective_cache_dir(opts: &CheckCliOpts) -> Option<PathBuf> {
    if let Some(dir) = &opts.cache_dir {
        return Some(dir.clone());
    }
    std::env::var_os("CELLPROOF_CACHE_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

fn collect_git_changed_paths(
    root: &Path,
    base: Option<&str>,
    global_invalidate_paths: &[PathBuf],
) -> Result<Option<BTreeSet<PathBuf>>, String> {
    if let Some(b) = base {
        let trimmed = b.trim();
        if trimmed.is_empty() || trimmed.starts_with('-') {
            return Err(format!(
                "InvalidBaseRef: invalid --base git revision '{b}' (must be non-empty and not start with '-')"
            ));
        }
    }

    let top_out = match Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["rev-parse", "--show-toplevel"])
        .output()
    {
        Ok(o) if o.status.success() => o,
        _ => return Ok(None),
    };
    let top_str = String::from_utf8_lossy(&top_out.stdout).trim().to_string();
    if top_str.is_empty() {
        return Ok(None);
    }
    let git_top = PathBuf::from(top_str);

    let mut changed = BTreeSet::new();
    let mut record_lines = |bytes: &[u8]| {
        for raw in String::from_utf8_lossy(bytes).lines() {
            let trimmed = raw.trim();
            if !trimmed.is_empty() {
                changed.insert(normalize_cmp_path(&git_top.join(trimmed)));
            }
        }
    };

    if let Some(b) = base {
        let diff = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["diff", "--name-only", b.trim()])
            .output()
            .map_err(|e| format!("failed to run git diff against '{}': {e}", b.trim()))?;
        if !diff.status.success() {
            return Err(format!(
                "git diff --name-only {} failed: {}",
                b.trim(),
                String::from_utf8_lossy(&diff.stderr).trim()
            ));
        }
        record_lines(&diff.stdout);
        if let Ok(cached) = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["diff", "--name-only", "--cached"])
            .output()
        {
            if cached.status.success() {
                record_lines(&cached.stdout);
            }
        }
    } else {
        let diff_head = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["diff", "--name-only", "HEAD"])
            .output();
        match diff_head {
            Ok(o) if o.status.success() => {
                record_lines(&o.stdout);
            }
            _ => {
                if let Ok(unstaged) = Command::new("git")
                    .arg("-C")
                    .arg(root)
                    .args(["diff", "--name-only"])
                    .output()
                {
                    if unstaged.status.success() {
                        record_lines(&unstaged.stdout);
                    }
                }
                if let Ok(staged) = Command::new("git")
                    .arg("-C")
                    .arg(root)
                    .args(["diff", "--name-only", "--cached"])
                    .output()
                {
                    if staged.status.success() {
                        record_lines(&staged.stdout);
                    }
                }
            }
        }
    }

    if let Ok(untracked) = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["ls-files", "--others", "--exclude-standard"])
        .output()
    {
        if untracked.status.success() {
            record_lines(&untracked.stdout);
        }
    }

    // Global trust-root invalidation: if manifest, lock, or keys changed, re-check all targets.
    let norm_globals: Vec<PathBuf> = global_invalidate_paths
        .iter()
        .map(|p| normalize_cmp_path(p))
        .collect();
    let cellproof_dir = normalize_cmp_path(&root.join(".cellproof"));
    for ch in &changed {
        if norm_globals.iter().any(|g| g == ch) || ch.starts_with(&cellproof_dir) {
            return Ok(None);
        }
    }

    Ok(Some(changed))
}

fn target_intersects_changes(
    target: &ManifestTarget,
    spec_doc: &SpecTomlDoc,
    root: &Path,
    changed: &BTreeSet<PathBuf>,
) -> bool {
    let entry_path = resolve_under(root, &target.entry);
    let spec_path = resolve_under(root, &target.spec);
    if changed.contains(&normalize_cmp_path(&entry_path))
        || changed.contains(&normalize_cmp_path(&spec_path))
    {
        return true;
    }
    if let Ok(closure) = discover_source_closure(&entry_path) {
        for f in closure {
            if changed.contains(&normalize_cmp_path(&f)) {
                return true;
            }
        }
    }
    let spec_dir = spec_path.parent().unwrap_or(root);
    let extra_paths = [
        spec_doc.lean_model.as_deref(),
        spec_doc.manual_lean.as_deref(),
        spec_doc.residuals.as_deref(),
        spec_doc.v4_spec.as_deref(),
        spec_doc.v4_proof.as_deref(),
    ];
    for p in extra_paths.into_iter().flatten() {
        if changed.contains(&normalize_cmp_path(&resolve_under(root, p)))
            || changed.contains(&normalize_cmp_path(&resolve_under(spec_dir, p)))
        {
            return true;
        }
    }
    for f in &spec_doc.functions {
        for p in [
            f.lean_model.as_deref(),
            f.v4_spec.as_deref(),
            f.v4_proof.as_deref(),
        ]
        .into_iter()
        .flatten()
        {
            if changed.contains(&normalize_cmp_path(&resolve_under(root, p)))
                || changed.contains(&normalize_cmp_path(&resolve_under(spec_dir, p)))
            {
                return true;
            }
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn compute_target_cas_key(
    root: &Path,
    target: &ManifestTarget,
    lang: &str,
    target_req: &str,
    strict_spec: bool,
    allow_partial: bool,
    entry_path: &Path,
    spec_path: &Path,
) -> Option<String> {
    let spec_sha = sha256_file(spec_path).ok()?;
    let mut files =
        discover_source_closure(entry_path).unwrap_or_else(|_| vec![entry_path.to_path_buf()]);
    let mut rel_entries: Vec<(String, String)> = Vec::with_capacity(files.len());
    for f in files.drain(..) {
        let sha = sha256_file(&f).ok()?;
        let rel = f
            .strip_prefix(root)
            .unwrap_or(&f)
            .to_string_lossy()
            .replace('\\', "/");
        rel_entries.push((rel, sha));
    }
    rel_entries.sort();
    rel_entries.dedup();

    let spec_rel = spec_path
        .strip_prefix(root)
        .unwrap_or(spec_path)
        .to_string_lossy()
        .replace('\\', "/");

    let mut payload = Vec::new();
    payload.extend_from_slice(b"CELLPROOF-PROOF-CACHE-V1\0");
    let push_field = |buf: &mut Vec<u8>, s: &str| {
        buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
        buf.extend_from_slice(s.as_bytes());
    };
    push_field(&mut payload, env!("CARGO_PKG_VERSION"));
    push_field(&mut payload, &target.name);
    push_field(&mut payload, lang);
    push_field(&mut payload, target.function.as_deref().unwrap_or("*"));
    push_field(&mut payload, target_req);
    payload.push(u8::from(strict_spec));
    payload.push(u8::from(allow_partial));
    payload.push(u8::from(target.v4_auto));
    push_field(&mut payload, &spec_rel);
    push_field(&mut payload, &spec_sha);
    payload.extend_from_slice(&(rel_entries.len() as u32).to_le_bytes());
    for (rel, sha) in rel_entries {
        push_field(&mut payload, &rel);
        push_field(&mut payload, &sha);
    }
    Some(sha256_hex(&payload))
}

fn try_restore_from_cas(
    cas_file: &Path,
    receipt_path: &Path,
    root: &Path,
    req_level: &str,
    allow_partial: bool,
) -> Option<(String, Option<String>)> {
    if !cas_file.is_file() {
        return None;
    }
    let receipt = load_receipt(cas_file).ok()?;
    verify_receipt_freshness(&receipt, root, Some(req_level), allow_partial).ok()?;
    let bytes = std::fs::read(cas_file).ok()?;
    if let Some(parent) = receipt_path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    std::fs::write(receipt_path, &bytes).ok()?;
    Some((receipt.assurance_level, receipt.artifact_path))
}

fn store_receipt_in_cas(cas_file: &Path, receipt_path: &Path) {
    let Ok(bytes) = std::fs::read(receipt_path) else {
        return;
    };
    let Some(parent) = cas_file.parent() else {
        return;
    };
    if std::fs::create_dir_all(parent).is_err() {
        return;
    }
    let tmp_name = format!(
        ".tmp-{}-{}.proof.json",
        std::process::id(),
        sha256_hex(&bytes).get(..12).unwrap_or("x")
    );
    let tmp_path = parent.join(tmp_name);
    if std::fs::write(&tmp_path, &bytes).is_ok() {
        let _ = std::fs::rename(&tmp_path, cas_file).or_else(|_| {
            let _ = std::fs::remove_file(&tmp_path);
            std::fs::write(cas_file, &bytes)
        });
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
            v4_auto: doc.v4_auto,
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
    trusted_pks: &[[u8; 32]],
    revoked_pks: &[[u8; 32]],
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
            if trusted_pks.is_empty() {
                return None;
            }
            verify_pce_at_exec_with_revocation(
                &bytes,
                trusted_pks,
                revoked_pks,
                Some(req_level),
                allow_partial,
            )
            .ok()?;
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
    let revoked_path = manifest
        .workspace
        .revoked
        .as_deref()
        .map(|p| resolve_under(root, p));
    let lock_threshold = manifest.workspace.threshold.unwrap_or(1).max(1);
    if let Some(lp) = &lock_path {
        let locked_entries = verify_lock_file_with_policy(
            lp,
            pubkey_path.as_deref(),
            None,
            revoked_path.as_deref(),
            lock_threshold,
            root,
        )?;
        let resolved_specs: Vec<PathBuf> = manifest
            .targets
            .iter()
            .map(|t| resolve_under(root, &t.spec))
            .collect();
        let spec_refs: Vec<&Path> = resolved_specs.iter().map(PathBuf::as_path).collect();
        ensure_specs_pinned_in_lock(root, lp, &locked_entries, &spec_refs)?;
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
    let mut trusted_pks: Vec<[u8; 32]> = pubkey_path
        .as_deref()
        .and_then(|p| read_trusted_pubkeys(p).ok())
        .unwrap_or_default();
    if let Some(sk) = signing_key {
        let pk = sk.verifying_key().to_bytes();
        if !trusted_pks.contains(&pk) {
            trusted_pks.push(pk);
        }
    }
    let revoked_pks = read_revoked_pubkeys(revoked_path.as_deref(), pubkey_path.as_deref(), root)?;

    let effective_cache_dir = resolve_effective_cache_dir(opts);
    let changed_set: Option<BTreeSet<PathBuf>> = if opts.changed || opts.base.is_some() {
        let mut globals = vec![manifest_path.clone()];
        if let Some(lp) = &lock_path {
            globals.push(lp.clone());
        }
        if let Some(pp) = &pubkey_path {
            globals.push(pp.clone());
        }
        if let Some(rp) = &revoked_path {
            globals.push(rp.clone());
        }
        collect_git_changed_paths(root, opts.base.as_deref(), &globals)?
    } else {
        None
    };

    let total_targets = manifest.targets.len();
    let worker_count = opts
        .jobs
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get().min(8))
                .unwrap_or(4)
        })
        .max(1)
        .min(total_targets.max(1));

    let results: Vec<CheckTargetResult> = if worker_count > 1 && total_targets > 1 {
        let next_idx = AtomicUsize::new(0);
        let slots: Mutex<Vec<Option<CheckTargetResult>>> = Mutex::new(vec![None; total_targets]);
        let targets_ref = &manifest.targets;
        let receipts_dir_ref = &receipts_dir;
        let default_req_ref = default_require.as_str();
        let trusted_pks_ref = &trusted_pks;
        let revoked_pks_ref = &revoked_pks;
        let changed_ref = changed_set.as_ref();
        let cache_dir_ref = effective_cache_dir.as_deref();
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(|| loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    if idx >= total_targets {
                        break;
                    }
                    let res = check_single_target(
                        runner,
                        &targets_ref[idx],
                        root,
                        receipts_dir_ref,
                        default_req_ref,
                        strict_spec,
                        opts,
                        signing_key,
                        trusted_pks_ref,
                        revoked_pks_ref,
                        changed_ref,
                        cache_dir_ref,
                    );
                    slots.lock().unwrap()[idx] = Some(res);
                });
            }
        });
        slots.into_inner().unwrap().into_iter().flatten().collect()
    } else {
        manifest
            .targets
            .iter()
            .map(|target| {
                check_single_target(
                    runner,
                    target,
                    root,
                    &receipts_dir,
                    &default_require,
                    strict_spec,
                    opts,
                    signing_key,
                    &trusted_pks,
                    &revoked_pks,
                    changed_set.as_ref(),
                    effective_cache_dir.as_deref(),
                )
            })
            .collect()
    };

    let proved_targets = results.iter().filter(|r| r.ok).count();
    let cached_targets = results.iter().filter(|r| r.cached).count();
    let failed_targets = results.iter().filter(|r| !r.ok).count();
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

#[allow(clippy::too_many_arguments)]
fn check_single_target(
    runner: &dyn CommandRunner,
    target: &ManifestTarget,
    root: &Path,
    receipts_dir: &Path,
    default_require: &str,
    strict_spec: bool,
    opts: &CheckCliOpts,
    signing_key: Option<&SigningKey>,
    trusted_pks: &[[u8; 32]],
    revoked_pks: &[[u8; 32]],
    changed_paths: Option<&BTreeSet<PathBuf>>,
    cache_dir: Option<&Path>,
) -> CheckTargetResult {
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
        .unwrap_or_else(|| String::from(default_require));

    let spec_doc = match load_spec_toml(&spec_path) {
        Ok(d) => d,
        Err(e) => {
            return CheckTargetResult {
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
            };
        }
    };

    let lang = target
        .language
        .clone()
        .or_else(|| spec_doc.language.clone())
        .or_else(|| infer_language(&entry_path).map(String::from))
        .unwrap_or_else(|| String::from("unknown"));

    let should_build =
        (target.build || !target.targets.is_empty()) && is_compiled_binary_language(&lang);
    let target_affected = changed_paths
        .map(|ch| target_intersects_changes(target, &spec_doc, root, ch))
        .unwrap_or(true);
    let allow_cache_lookup = !opts.force || !target_affected;

    // 1. Incremental Merkle-freshness local receipt check (< 1 ms)
    if allow_cache_lookup {
        if let Some((lvl, art, pce_signed)) = check_cached_receipt(
            &receipt_path,
            root,
            &target_req,
            opts.allow_partial,
            opts.sign && (target.build || !target.targets.is_empty()),
            trusted_pks,
            revoked_pks,
        ) {
            let detail = if !target_affected {
                String::from("unchanged (--changed): receipt & Merkle closure fresh")
            } else {
                String::from("cache hit: Merkle source closure, spec & artifact fresh")
            };
            return CheckTargetResult {
                name: target.name.clone(),
                language: lang,
                ok: true,
                cached: true,
                assurance_level: lvl,
                receipt_path: receipt_str,
                artifact_path: art,
                pce_v2_signed: pce_signed,
                elapsed_ms: t_start.elapsed().as_millis() as u64,
                detail,
            };
        }
    }

    // 1b. Shared Content-Addressed Proof Cache lookup for source targets (`--cache-dir` / `CELLPROOF_CACHE_DIR`)
    let cas_file_opt: Option<PathBuf> = if !should_build {
        cache_dir.and_then(|cdir| {
            let key = compute_target_cas_key(
                root,
                target,
                &lang,
                &target_req,
                strict_spec,
                opts.allow_partial,
                &entry_path,
                &spec_path,
            )?;
            Some(cdir.join("v1").join(format!("{key}.proof.json")))
        })
    } else {
        None
    };

    if allow_cache_lookup {
        if let Some(ref cas_file) = cas_file_opt {
            if let Some((lvl, art)) = try_restore_from_cas(
                cas_file,
                &receipt_path,
                root,
                &target_req,
                opts.allow_partial,
            ) {
                return CheckTargetResult {
                    name: target.name.clone(),
                    language: lang,
                    ok: true,
                    cached: true,
                    assurance_level: lvl,
                    receipt_path: receipt_str,
                    artifact_path: art,
                    pce_v2_signed: false,
                    elapsed_ms: t_start.elapsed().as_millis() as u64,
                    detail: String::from("shared proof-cache hit: Merkle closure & spec verified"),
                };
            }
        }
    }

    // 2. Cache miss / stale / --force: run build+B2 or source verification

    if should_build {
        let fns = match spec_doc.resolved_functions(target.function.as_deref()) {
            Ok(f) => f,
            Err(e) => {
                return CheckTargetResult {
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
                };
            }
        };
        let src_text_opt = entry_path
            .is_file()
            .then(|| std::fs::read_to_string(&entry_path).ok())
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
        let mut fn_iter = fns.into_iter();
        let first = fn_iter.next();
        let (contract, param_order, return_type) = match first {
            Some(f) => {
                let po = resolve_po(&f.function, f.param_order);
                (
                    Some(ContractSpec {
                        function: f.function,
                        params: f.params,
                        requires_expr: f.requires,
                        ensures_expr: f.ensures,
                    }),
                    po,
                    f.return_type,
                )
            }
            None => (None, Vec::new(), String::from("u64")),
        };
        let extra_contracts: Vec<FunctionVerifyTarget> = fn_iter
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
        CheckTargetResult {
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
        }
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
            v4_auto: target.v4_auto,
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
                    if let Some(ref cas_file) = cas_file_opt {
                        store_receipt_in_cas(cas_file, &receipt_path);
                    }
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
                CheckTargetResult {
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
                }
            }
            Err(e) => CheckTargetResult {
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
            },
        }
    }
}

/// Render a `CheckSuiteReport` as SARIF 2.1.0 JSON for GitHub Code Scanning & IDE diagnostics.
pub fn render_check_sarif(rep: &CheckSuiteReport) -> String {
    let mut results = Vec::new();
    for t in &rep.targets {
        if !t.ok {
            results.push(serde_json::json!({
                "ruleId": "cellproof/verification-failed",
                "level": "error",
                "message": { "text": format!("Target '{}' ({}) failed: {}", t.name, t.language, t.detail) },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": t.receipt_path }
                    }
                }]
            }));
        } else {
            results.push(serde_json::json!({
                "ruleId": "cellproof/verified",
                "level": "note",
                "message": { "text": format!("Target '{}' ({}) verified at {} ({})", t.name, t.language, t.assurance_level, t.detail) },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": t.receipt_path }
                    }
                }]
            }));
        }
    }
    let sarif = serde_json::json!({
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "cellproof",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/dxsl-org/cellproof",
                    "rules": [
                        {
                            "id": "cellproof/verification-failed",
                            "shortDescription": { "text": "Formal verification target failed or returned counterexample" }
                        },
                        {
                            "id": "cellproof/verified",
                            "shortDescription": { "text": "Formal verification target mathematically proved" }
                        }
                    ]
                }
            },
            "results": results
        }]
    });
    serde_json::to_string_pretty(&sarif).unwrap()
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}

/// Render a `CheckSuiteReport` as JUnit XML for CI pipelines.
pub fn render_check_junit(rep: &CheckSuiteReport) -> String {
    let suite_name = rep
        .workspace_name
        .as_deref()
        .unwrap_or("cellproof-workspace");
    let total_ms: u64 = rep.targets.iter().map(|t| t.elapsed_ms).sum();
    let mut out = String::new();
    out.push_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
    out.push_str(&format!(
        "<testsuites tests=\"{}\" failures=\"{}\" time=\"{:.3}\">\n",
        rep.total_targets,
        rep.failed_targets,
        total_ms as f64 / 1000.0
    ));
    out.push_str(&format!(
        "  <testsuite name=\"{}\" tests=\"{}\" failures=\"{}\" time=\"{:.3}\">\n",
        xml_escape(suite_name),
        rep.total_targets,
        rep.failed_targets,
        total_ms as f64 / 1000.0
    ));
    for t in &rep.targets {
        out.push_str(&format!(
            "    <testcase classname=\"cellproof.{}\" name=\"{}\" time=\"{:.3}\"",
            xml_escape(&t.language),
            xml_escape(&t.name),
            t.elapsed_ms as f64 / 1000.0
        ));
        if t.ok {
            out.push_str("/>\n");
        } else {
            out.push_str(">\n");
            out.push_str(&format!(
                "      <failure message=\"{}\">{}</failure>\n",
                xml_escape(&format!("Verification failed ({})", t.assurance_level)),
                xml_escape(&t.detail)
            ));
            out.push_str("    </testcase>\n");
        }
    }
    out.push_str("  </testsuite>\n</testsuites>\n");
    out
}

/// Compute a deterministic Merkle fingerprint across `cellproof.toml` and every target's spec +
/// source closure for zero-dependency incremental `--watch` mode.
pub fn compute_workspace_watch_fingerprint(
    root: &Path,
    manifest_override: Option<&Path>,
) -> String {
    let mut acc = String::new();
    let manifest_path = manifest_override
        .map(|p| resolve_under(root, p))
        .unwrap_or_else(|| root.join("cellproof.toml"));
    if let Ok(h) = sha256_file(&manifest_path) {
        acc.push_str(&format!("manifest:{h}\n"));
    }
    let targets: Vec<ManifestTarget> = if manifest_path.is_file() {
        std::fs::read_to_string(&manifest_path)
            .ok()
            .and_then(|t| toml::from_str::<CellProofManifest>(&t).ok())
            .map(|m| m.targets)
            .unwrap_or_default()
    } else {
        auto_discover_targets(root).unwrap_or_default()
    };
    for t in &targets {
        let sp = resolve_under(root, &t.spec);
        let sh = sha256_file(&sp).unwrap_or_else(|_| String::from("missing"));
        acc.push_str(&format!("spec:{}:{sh}\n", t.name));
        let ep = resolve_under(root, &t.entry);
        let files = discover_source_closure(&ep).unwrap_or_else(|_| vec![ep]);
        for f in files {
            let fh = sha256_file(&f).unwrap_or_else(|_| String::from("missing"));
            acc.push_str(&format!("src:{}:{fh}\n", f.display()));
        }
    }
    sha256_hex(acc.as_bytes())
}

fn print_check_report(rep: &CheckSuiteReport, opts: &CheckCliOpts) {
    let fmt = if opts.json && opts.format == "text" {
        "json"
    } else {
        opts.format.as_str()
    };
    match fmt {
        "json" => println!("{}", serde_json::to_string_pretty(rep).unwrap()),
        "sarif" => println!("{}", render_check_sarif(rep)),
        "junit" => print!("{}", render_check_junit(rep)),
        _ => {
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
    }
}

pub fn run_check(opts: CheckCliOpts) -> ExitCode {
    let runner = LocalSandboxedRunner::new();
    let run_once = |o: &CheckCliOpts| match execute_check_with_runner(&runner, o, None) {
        Ok(rep) => {
            print_check_report(&rep, o);
            if rep.ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(err) => {
            if o.json || o.format == "json" {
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
    };

    let mut last_code = run_once(&opts);
    if !opts.watch {
        return last_code;
    }

    let mut prev_fp = compute_workspace_watch_fingerprint(&opts.root, opts.manifest.as_deref());
    let poll = Duration::from_millis(opts.poll_ms.max(50));
    let mut cycles = 1usize;
    loop {
        if let Some(max_c) = opts.max_cycles {
            if cycles >= max_c {
                return last_code;
            }
        }
        std::thread::sleep(poll);
        cycles += 1;
        let cur_fp = compute_workspace_watch_fingerprint(&opts.root, opts.manifest.as_deref());
        if cur_fp != prev_fp {
            prev_fp = cur_fp;
            last_code = run_once(&opts);
        }
    }
}
