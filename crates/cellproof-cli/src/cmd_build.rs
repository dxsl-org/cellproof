// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof build`: Hybrid Cross-Platform Compiler + Binary Verification + `CPRF` Attestation.
//!
//! Compiles Rust, Zig, C, and C++ targeting Windows (PE32+), Linux (ELF64), macOS (Mach-O 64),
//! and CellOS (freestanding ELF64), running locally (Zig unified backend / host toolchain),
//! via WSL/Docker, or offloaded over `CPW1` to a `cellproof daemon`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use cellproof_core::binary::{
    extract_binary_proof_note, is_compiled_binary_language, TargetTriple,
};
use cellproof_core::pce::sign_binary_pce_v2;
use cellproof_core::receipt::{hex_decode_exact, unpack_elf_note};
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_core::wire::{BuildJobRequest, VerifyLanguage, VerifyVerdict};
use cellproof_engine::compiler::{
    build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest, CompilerBackend,
    FunctionVerifyTarget,
};
use cellproof_engine::freshness::{discover_source_closure, sha256_file};
use cellproof_engine::runner::container::ContainerRunner;
use cellproof_engine::runner::daemon_client::Cpw1Client;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::wsl::WslRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};

use ed25519_dalek::SigningKey;

use crate::cmd_binary::resign_macho_adhoc_if_needed;
use crate::cmd_lock::{enforce_workspace_lock_policy, unlock_signing_key};
use crate::cmd_scan::infer_language;
use crate::cmd_verify::load_spec_toml;

pub struct BuildCliOpts {
    pub entry: PathBuf,
    pub targets: Vec<String>,
    pub all_platforms: bool,
    pub lang: Option<String>,
    pub kind: String,
    pub mode: String,
    pub backend: String,
    pub strict_zero_llvm: bool,
    pub release: bool,
    pub sign: bool,
    pub key: Option<PathBuf>,
    pub passphrase_env: Option<String>,
    pub passphrase_stdin: bool,
    pub spec: Option<PathBuf>,
    pub lock: Option<PathBuf>,
    pub pubkey: Option<PathBuf>,
    pub function: Option<String>,
    pub runner: String,
    pub daemon_addr: String,
    pub watch_dir: Option<PathBuf>,
    pub worker_key: Option<String>,
    pub out_dir: PathBuf,
    pub receipt_out: Option<PathBuf>,
    pub strict_spec: bool,
    pub verify_source: bool,
    pub json: bool,
}

fn resolve_targets(targets: &[String], all_platforms: bool) -> Result<Vec<TargetTriple>, String> {
    if all_platforms {
        return Ok(vec![
            TargetTriple::parse("windows-x64").unwrap(),
            TargetTriple::parse("linux-x64").unwrap(),
            TargetTriple::parse("macos-arm64").unwrap(),
        ]);
    }
    if targets.is_empty() {
        return Ok(vec![TargetTriple::host_default()]);
    }
    let mut out = Vec::new();
    for raw in targets {
        for part in raw.split(',') {
            let trimmed = part.trim();
            if trimmed.is_empty() {
                continue;
            }
            out.push(TargetTriple::parse(trimmed).map_err(String::from)?);
        }
    }
    if out.is_empty() {
        out.push(TargetTriple::host_default());
    }
    Ok(out)
}

fn lang_to_wire(lang: &str) -> Result<VerifyLanguage, String> {
    match lang.to_ascii_lowercase().as_str() {
        "rust" | "rs" => Ok(VerifyLanguage::Rust),
        "c" => Ok(VerifyLanguage::C),
        "cpp" | "c++" => Ok(VerifyLanguage::Cpp),
        "zig" => Ok(VerifyLanguage::Zig),
        other => Err(format!(
            "SourceOnlyLanguage: '{other}' cannot be compiled via CPW1 build job (supported: rust, zig, c, cpp)"
        )),
    }
}

pub(crate) fn build_daemon_bundle(
    entry: &Path,
    spec: Option<&Path>,
    function_override: Option<&str>,
    strict_spec: bool,
) -> Result<(Vec<u8>, [u8; 32], String), String> {
    let entry_canon = std::fs::canonicalize(entry)
        .map_err(|e| format!("cannot resolve {}: {e}", entry.display()))?;
    let closure_files = discover_source_closure(&entry_canon).map_err(|e| e.to_string())?;

    let bundle_root = if entry_canon.is_dir() {
        entry_canon.clone()
    } else {
        let fname = entry_canon
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("");
        if matches!(fname, "Cargo.toml" | "build.zig") {
            entry_canon
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_else(|| entry_canon.clone())
        } else if matches!(fname, "lib.rs" | "main.rs")
            && entry_canon
                .parent()
                .and_then(Path::parent)
                .is_some_and(|gp| gp.join("Cargo.toml").is_file())
        {
            entry_canon
                .parent()
                .unwrap()
                .parent()
                .unwrap()
                .to_path_buf()
        } else {
            entry_canon
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_else(|| PathBuf::from("."))
        }
    };

    let mut files = BTreeMap::new();
    for f in &closure_files {
        let content = std::fs::read_to_string(f)
            .map_err(|e| format!("cannot read source closure file {}: {e}", f.display()))?;
        let rel = f
            .strip_prefix(&bundle_root)
            .ok()
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .filter(|s| !s.is_empty() && !s.starts_with('/'))
            .unwrap_or_else(|| {
                f.file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("main.rs")
                    .to_string()
            });
        files.insert(rel, content);
    }

    let entry_rel = if entry_canon.is_dir() {
        if files.contains_key("Cargo.toml") {
            String::from("Cargo.toml")
        } else if files.contains_key("build.zig") {
            String::from("build.zig")
        } else {
            String::from(".")
        }
    } else {
        entry_canon
            .strip_prefix(&bundle_root)
            .ok()
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| {
                entry_canon
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("main.rs")
                    .to_string()
            })
    };

    let mut spec_sha = [0u8; 32];
    let mut spec_rel_opt: Option<String> = None;
    let mut fn_name = function_override.unwrap_or_default().to_string();
    if let Some(sp) = spec {
        let s_text = std::fs::read_to_string(sp)
            .map_err(|e| format!("cannot read spec {}: {e}", sp.display()))?;
        let s_name = sp
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("target.spec.toml")
            .to_string();
        if fn_name.is_empty() {
            if let Ok(doc) = load_spec_toml(sp) {
                fn_name = doc.function.unwrap_or_default();
            }
        }
        let hex = sha256_file(sp).map_err(|e| e.to_string())?;
        spec_sha = hex_decode_exact::<32>(&hex).map_err(|e| e.to_string())?;
        files.insert(s_name.clone(), s_text);
        spec_rel_opt = Some(s_name);
    }

    let mut bundle_obj = serde_json::json!({
        "entry_file": entry_rel,
        "function": fn_name,
        "strict_spec": strict_spec,
        "files": files,
    });
    if let Some(sr) = spec_rel_opt {
        bundle_obj["spec_file"] = serde_json::Value::String(sr);
    }
    let bundle_bytes = serde_json::to_vec(&bundle_obj).map_err(|e| e.to_string())?;
    Ok((bundle_bytes, spec_sha, fn_name))
}

fn run_build_via_daemon(
    opts: &BuildCliOpts,
    lang: &str,
    targets: &[TargetTriple],
    is_shared: bool,
    zero_llvm: bool,
    signing_key: Option<&SigningKey>,
) -> Result<serde_json::Value, String> {
    let resolved_key = opts
        .worker_key
        .clone()
        .or_else(|| std::env::var("CELLPROOF_WORKER_KEY").ok())
        .filter(|k| !k.trim().is_empty())
        .map(String::into_bytes);
    if signing_key.is_some() && resolved_key.is_none() {
        return Err(String::from(
            "SecurityRefused: --sign with --runner daemon requires --worker-key or CELLPROOF_WORKER_KEY to authenticate daemon replies",
        ));
    }
    let client = if let Some(dir) = &opts.watch_dir {
        Cpw1Client::watch_dir(dir.clone())
    } else {
        Cpw1Client::tcp(opts.daemon_addr.clone())
    }
    .with_optional_worker_key(resolved_key);
    let wire_lang = lang_to_wire(lang)?;
    let (bundle_bytes, spec_sha, fn_name) = build_daemon_bundle(
        &opts.entry,
        opts.spec.as_deref(),
        opts.function.as_deref(),
        opts.strict_spec,
    )?;
    let bundle_sha: [u8; 32] =
        hex_decode_exact(&cellproof_core::receipt::sha256_hex(&bundle_bytes)).unwrap_or([0u8; 32]);
    let mut results = Vec::new();
    let mut all_ok = true;

    for target in targets {
        let mut jb = [0u8; 8];
        getrandom::fill(&mut jb).map_err(|e| format!("CSPRNG error: {e}"))?;
        let job_id = u64::from_le_bytes(jb).max(1);
        let req = BuildJobRequest {
            job_id,
            language: wire_lang,
            verify_source: opts.verify_source,
            verify_binary: true,
            release_opt: opts.release,
            shared_lib: is_shared,
            zero_llvm,
            timeout_ms: 90_000,
            spec_sha256: spec_sha,
            source_bundle_sha256: bundle_sha,
            target_triple: String::from(target.canonical_slug()),
            function: fn_name.clone(),
            bundle: bundle_bytes.clone(),
        };
        let rep = client.submit_build(&req)?;
        let ok = rep.verdict == VerifyVerdict::Proved;
        if !ok {
            all_ok = false;
        }
        let target_dir = opts.out_dir.join(target.canonical_slug());
        std::fs::create_dir_all(&target_dir)
            .map_err(|e| format!("mkdir {}: {e}", target_dir.display()))?;
        let safe_name = if rep.artifact_name.is_empty() {
            target.artifact_filename("app", is_shared)
        } else {
            let n = &rep.artifact_name;
            if n.contains('/')
                || n.contains('\\')
                || n.contains('\0')
                || n == "."
                || n == ".."
                || Path::new(n).file_name().and_then(|f| f.to_str()) != Some(n.as_str())
            {
                return Err(format!(
                    "SecurityRefused: invalid daemon artifact_name '{n}'"
                ));
            }
            n.clone()
        };
        let out_file = target_dir.join(safe_name);
        let mut cprf_valid = false;
        let mut pce_v2_signed = false;
        if !rep.artifact_bytes.is_empty() {
            let note_v1 = extract_binary_proof_note(&rep.artifact_bytes);
            cprf_valid = note_v1.is_some();
            if ok {
                if let Some(sk) = signing_key {
                    let raw_v1 = note_v1.ok_or_else(|| {
                        format!(
                            "MissingProofNote: daemon artifact for {} lacks embedded CPRF v1 note",
                            target.canonical_slug()
                        )
                    })?;
                    let summary = unpack_elf_note(&raw_v1).map_err(|e| e.to_string())?;
                    let signed =
                        sign_binary_pce_v2(&rep.artifact_bytes, &summary, sk).map_err(|e| {
                            format!("CPRF v2 sign failed for {}: {e}", target.canonical_slug())
                        })?;
                    std::fs::write(&out_file, &signed)
                        .map_err(|e| format!("write {}: {e}", out_file.display()))?;
                    resign_macho_adhoc_if_needed(&out_file, &signed);
                    pce_v2_signed = true;
                } else {
                    std::fs::write(&out_file, &rep.artifact_bytes)
                        .map_err(|e| format!("write {}: {e}", out_file.display()))?;
                }
            } else {
                std::fs::write(&out_file, &rep.artifact_bytes)
                    .map_err(|e| format!("write {}: {e}", out_file.display()))?;
            }
        }
        results.push(serde_json::json!({
            "target": target.canonical_slug(),
            "verdict": rep.verdict.as_str(),
            "assurance": rep.assurance.as_str(),
            "artifact_path": out_file.to_string_lossy().replace('\\', "/"),
            "cprf_embedded": cprf_valid,
            "pce_v2_signed": pce_v2_signed,
            "elapsed_ms": rep.elapsed_ms,
            "summary": rep.summary,
        }));
    }

    Ok(serde_json::json!({
        "ok": all_ok,
        "transport": if opts.watch_dir.is_some() { "cpw1-watch-dir" } else { "cpw1-tcp" },
        "language": lang,
        "artifacts": results,
    }))
}

pub fn run_build(opts: BuildCliOpts) -> ExitCode {
    let required_specs: Vec<&Path> = opts.spec.as_deref().into_iter().collect();
    if let Err(e) = enforce_workspace_lock_policy(
        Path::new("."),
        opts.lock.as_deref(),
        opts.pubkey.as_deref(),
        None,
        None,
        &required_specs,
    ) {
        eprintln!("cellproof build: {e}");
        return ExitCode::from(1);
    }

    let lang = match opts
        .lang
        .clone()
        .or_else(|| infer_language(&opts.entry).map(String::from))
    {
        Some(l) => l,
        None => {
            eprintln!(
                "cellproof build: cannot infer language for {} (pass --lang rust|zig|c|cpp)",
                opts.entry.display()
            );
            return ExitCode::from(2);
        }
    };
    if !is_compiled_binary_language(&lang) {
        let msg = format!(
            "SourceOnlyLanguage: '{lang}' is source-verified only; `cellproof build` supports rust, zig, c, cpp"
        );
        if opts.json {
            println!(
                "{}",
                serde_json::to_string_pretty(&serde_json::json!({ "ok": false, "error": msg }))
                    .unwrap()
            );
        } else {
            eprintln!("cellproof build: {msg}");
        }
        return ExitCode::from(1);
    }

    let targets = match resolve_targets(&opts.targets, opts.all_platforms) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("cellproof build: {e}");
            return ExitCode::from(2);
        }
    };
    let kind = match ArtifactKind::parse(&opts.kind) {
        Ok(k) => k,
        Err(e) => {
            eprintln!("cellproof build: {e}");
            return ExitCode::from(2);
        }
    };
    let mode = match BuildMode::parse(&opts.mode) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("cellproof build: {e}");
            return ExitCode::from(2);
        }
    };
    let backend = match CompilerBackend::parse(&opts.backend) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("cellproof build: {e}");
            return ExitCode::from(2);
        }
    };
    let effective_mode = mode.resolve(opts.release);
    let zero_llvm_hint =
        opts.strict_zero_llvm || backend.is_zero_llvm() || effective_mode == BuildMode::FastNative;

    let signing_key = if opts.sign {
        match unlock_signing_key(
            opts.key.as_deref(),
            opts.passphrase_env.as_deref(),
            opts.passphrase_stdin,
        ) {
            Ok(sk) => Some(sk),
            Err(e) => {
                eprintln!("cellproof build --sign: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    if opts.runner.eq_ignore_ascii_case("daemon") {
        let is_shared = cellproof_engine::compiler::detect_is_shared_lib(&opts.entry, &lang, kind);
        return match run_build_via_daemon(
            &opts,
            &lang,
            &targets,
            is_shared,
            zero_llvm_hint,
            signing_key.as_ref(),
        ) {
            Ok(val) => {
                if opts.json {
                    println!("{}", serde_json::to_string_pretty(&val).unwrap());
                } else {
                    println!(
                        "cellproof build (CPW1 daemon): ok={} targets={}",
                        val["ok"],
                        val["artifacts"].as_array().map_or(0, Vec::len)
                    );
                }
                if val["ok"].as_bool().unwrap_or(false) {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                }
            }
            Err(e) => {
                if opts.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(
                            &serde_json::json!({ "ok": false, "error": e })
                        )
                        .unwrap()
                    );
                } else {
                    eprintln!("cellproof build: {e}");
                }
                ExitCode::from(1)
            }
        };
    }

    let auto_runner = opts.runner.eq_ignore_ascii_case("auto");
    let runner: Box<dyn CommandRunner> = match opts.runner.to_ascii_lowercase().as_str() {
        "local" | "auto" => Box::new(LocalSandboxedRunner::new()),
        "wsl" => Box::new(WslRunner::new(None)),
        "docker" => Box::new(ContainerRunner::new(
            "docker",
            "cellproof-toolchains:latest",
        )),
        other => {
            eprintln!(
                "cellproof build: unknown runner '{other}' (expected auto|local|wsl|docker|daemon)"
            );
            return ExitCode::from(2);
        }
    };

    let (contract, param_order, return_type, extra_contracts) = if let Some(sp) = &opts.spec {
        let src_text_opt = opts
            .entry
            .is_file()
            .then(|| std::fs::read_to_string(&opts.entry).ok())
            .flatten();
        let resolve_po = |f_name: &str, spec_po: Vec<String>| -> Vec<String> {
            if let Some(src) = &src_text_opt {
                let extracted =
                    cellproof_core::subsets::extract_function_param_order(src, &lang, f_name);
                if !extracted.is_empty() {
                    return extracted;
                }
            }
            spec_po
        };
        match load_spec_toml(sp).and_then(|doc| doc.resolved_functions(opts.function.as_deref())) {
            Ok(mut fns) if !fns.is_empty() => {
                let first = fns.remove(0);
                let first_po = resolve_po(&first.function, first.param_order);
                let extras = fns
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
                (
                    Some(ContractSpec {
                        function: first.function,
                        params: first.params,
                        requires_expr: first.requires,
                        ensures_expr: first.ensures,
                    }),
                    first_po,
                    first.return_type,
                    extras,
                )
            }
            Ok(_) => (None, Vec::new(), String::from("u64"), Vec::new()),
            Err(e) => {
                eprintln!("cellproof build: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        (None, Vec::new(), String::from("u64"), Vec::new())
    };

    let (mut report, mut receipt_opt) = build_and_verify(
        runner.as_ref(),
        &BuildAndVerifyOpts {
            build: BuildRequest {
                language: lang.clone(),
                entry_path: opts.entry.clone(),
                targets: targets.clone(),
                kind,
                mode: effective_mode,
                backend,
                strict_zero_llvm: opts.strict_zero_llvm,
                release: opts.release,
                out_dir: opts.out_dir.clone(),
                limits: RunnerLimits::default(),
            },
            contract,
            param_order,
            return_type,
            extra_contracts,
            spec_path: opts.spec.clone(),
            strict_spec: opts.strict_spec,
            verify_source: opts.verify_source,
            source_optional: true,
            verify_binary: true,
            embed_cprf: true,
            project_root: PathBuf::from("."),
        },
    );

    // Automatic Tier-2 -> Tier-3 `CPW1` daemon offload when local toolchain lacks requested MaxOpt/cross target
    let can_offload = auto_runner
        && !report.ok
        && report
            .errors
            .iter()
            .any(|e| e.contains("ToolchainUnavailable") || e.contains("ZeroLlvmUnavailable"))
        && (opts.watch_dir.is_some() || std::env::var_os("CELLPROOF_WATCH_DIR").is_some());
    if can_offload {
        let mut offload_opts = opts;
        if offload_opts.watch_dir.is_none() {
            offload_opts.watch_dir = std::env::var_os("CELLPROOF_WATCH_DIR").map(PathBuf::from);
        }
        let is_shared =
            cellproof_engine::compiler::detect_is_shared_lib(&offload_opts.entry, &lang, kind);
        return match run_build_via_daemon(
            &offload_opts,
            &lang,
            &targets,
            is_shared,
            zero_llvm_hint,
            signing_key.as_ref(),
        ) {
            Ok(val) => {
                if offload_opts.json {
                    println!("{}", serde_json::to_string_pretty(&val).unwrap());
                } else {
                    println!(
                        "cellproof build (auto-offloaded via CPW1): ok={}",
                        val["ok"]
                    );
                }
                if val["ok"].as_bool().unwrap_or(false) {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                }
            }
            Err(e) => {
                eprintln!("cellproof build (CPW1 offload failed): {e}");
                ExitCode::from(1)
            }
        };
    }

    if let Some(sk) = &signing_key {
        if report.ok {
            for art in &mut report.artifacts {
                let art_path = PathBuf::from(&art.artifact_path);
                match std::fs::read(&art_path)
                    .map_err(|e| format!("read {}: {e}", art_path.display()))
                    .and_then(|bytes| {
                        let note_v1 = extract_binary_proof_note(&bytes).ok_or_else(|| {
                            format!(
                                "MissingProofNote: {} has no embedded CPRF v1 note to sign",
                                art_path.display()
                            )
                        })?;
                        let summary = unpack_elf_note(&note_v1).map_err(|e| e.to_string())?;
                        sign_binary_pce_v2(&bytes, &summary, sk).map_err(|e| e.to_string())
                    }) {
                    Ok(signed) => {
                        if let Err(e) = std::fs::write(&art_path, &signed) {
                            report.ok = false;
                            report
                                .errors
                                .push(format!("write signed {}: {e}", art_path.display()));
                        } else {
                            resign_macho_adhoc_if_needed(&art_path, &signed);
                            let signed_sha = cellproof_core::receipt::sha256_hex(&signed);
                            art.artifact_sha256 = signed_sha.clone();
                            if let Some(ref mut rec) = receipt_opt {
                                if rec.artifact_path.as_deref() == Some(art.artifact_path.as_str())
                                {
                                    rec.artifact_sha256 = Some(signed_sha);
                                }
                            }
                        }
                    }
                    Err(e) => {
                        report.ok = false;
                        report.errors.push(format!("CPRF v2 sign failed: {e}"));
                    }
                }
            }
        }
    }

    if let (Some(out_p), Some(receipt)) = (&opts.receipt_out, &receipt_opt) {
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
        println!("{}", serde_json::to_string_pretty(&report).unwrap());
    } else {
        for art in &report.artifacts {
            println!(
                "BUILT [{}] mode={} backend={} zero_llvm={} ({} {}, {}, cprf={}) -> {}",
                art.target_slug,
                art.build_mode,
                art.compiler_used,
                art.zero_llvm_active,
                art.inspection.format,
                art.inspection.arch,
                art.binary_assurance,
                art.cprf_embedded,
                art.artifact_path
            );
        }
        for err in &report.errors {
            eprintln!("ERROR: {err}");
        }
    }

    if report.ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
