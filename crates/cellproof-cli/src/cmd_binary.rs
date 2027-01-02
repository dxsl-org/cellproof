// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof inspect-bin`, `cellproof sign-bin`, and `cellproof verify-bin`:
//! Multi-format binary inspection (`B1`), automated SMT `QF_BV` machine-code verification (`B2`),
//! and `CPRF` v2 Ed25519-Signed Proof-Carrying Executable (PCE) signing & CellOS Loader exec gating
//! across ELF64, PE32+, and Mach-O 64.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use cellproof_core::binary::{
    embed_binary_proof_note, extract_binary_proof_note, inspect_binary, BinaryFormat, TargetTriple,
};
use cellproof_core::pce::{
    extract_binary_pce_v2, sign_binary_pce_v2, verify_pce_at_exec_with_revocation, PceNoteV2,
};
use cellproof_core::receipt::{hex_encode, unpack_elf_note};
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_engine::adapters::AdapterStatus;
use cellproof_engine::binary_verify::{
    hunt_binary_file, verify_binary_b1, verify_binary_b2_smt, BinaryCheckOptions, BinaryHuntOptions,
};
use cellproof_engine::freshness::load_receipt;
use cellproof_engine::runner::container::ContainerRunner;
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::wsl::WslRunner;
use cellproof_engine::runner::{CommandRunner, RunnerLimits};

use crate::cmd_lock::{read_revoked_pubkeys, read_trusted_pubkeys, unlock_signing_key};
use crate::cmd_verify::load_spec_toml;

pub struct InspectBinOpts {
    pub binary: PathBuf,
    pub function: Option<String>,
    pub spec: Option<PathBuf>,
    pub target: Option<String>,
    pub require_hardening: bool,
    pub strict_spec: bool,
    pub hunt: bool,
    pub unwind: u32,
    pub runner: String,
    pub json: bool,
}

pub struct SignBinOpts {
    pub binary: PathBuf,
    pub receipt: Option<PathBuf>,
    pub out: Option<PathBuf>,
    pub key: Option<PathBuf>,
    pub passphrase_env: Option<String>,
    pub passphrase_stdin: bool,
    pub json: bool,
}

pub struct VerifyBinOpts {
    pub binary: PathBuf,
    pub pubkey: PathBuf,
    pub revoked: Option<PathBuf>,
    pub require: Option<String>,
    pub allow_partial: bool,
    pub json: bool,
}

pub fn resign_macho_adhoc_if_needed(binary_path: &Path, bytes: &[u8]) {
    if inspect_binary(bytes)
        .map(|i| i.format == BinaryFormat::MachO64)
        .unwrap_or(false)
    {
        let p = binary_path.to_string_lossy();
        let ok = Command::new("codesign")
            .args(["--force", "--sign", "-", &p])
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        if !ok {
            let _ = Command::new("ldid").args(["-S", &p]).status();
        }
    }
}

/// Sign a verified ELF64 / PE32+ / Mach-O 64 binary with an Ed25519 `CPRF` v2 Proof-Carrying
/// Executable attestation binding its proof summary to `code_image_sha256`.
pub fn sign_binary_file(opts: &SignBinOpts) -> Result<serde_json::Value, String> {
    let mut raw = std::fs::read(&opts.binary)
        .map_err(|e| format!("cannot read binary {}: {e}", opts.binary.display()))?;

    let summary = if let Some(note_v1) = extract_binary_proof_note(&raw) {
        unpack_elf_note(&note_v1).map_err(|e| e.to_string())?
    } else if let Some(receipt_path) = &opts.receipt {
        let receipt = load_receipt(receipt_path).map_err(|e| e.to_string())?;
        let note_v1 = receipt.pack_elf_note().map_err(|e| e.to_string())?;
        raw = embed_binary_proof_note(&raw, &note_v1).map_err(|e| e.to_string())?;
        unpack_elf_note(&note_v1).map_err(|e| e.to_string())?
    } else {
        return Err(String::from(
            "MissingProofNote: binary has no embedded CPRF v1 note (pass --receipt <proof.json>)",
        ));
    };

    let sk = unlock_signing_key(
        opts.key.as_deref(),
        opts.passphrase_env.as_deref(),
        opts.passphrase_stdin,
    )?;
    let signed_bytes = sign_binary_pce_v2(&raw, &summary, &sk).map_err(|e| e.to_string())?;
    let out_path = opts.out.as_deref().unwrap_or(opts.binary.as_path());
    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("mkdir {}: {e}", parent.display()))?;
        }
    }
    std::fs::write(out_path, &signed_bytes)
        .map_err(|e| format!("write signed binary {}: {e}", out_path.display()))?;
    resign_macho_adhoc_if_needed(out_path, &signed_bytes);

    let raw_v2 = extract_binary_pce_v2(&signed_bytes)
        .ok_or_else(|| String::from("internal error: embedded CPRF v2 note unreadable"))?;
    let note_v2 = PceNoteV2::unpack(&raw_v2).map_err(|e| e.to_string())?;

    Ok(serde_json::json!({
        "ok": true,
        "format": "cprf-v2-signed-pce",
        "output_path": out_path.to_string_lossy().replace('\\', "/"),
        "assurance_level": note_v2.assurance_level,
        "proved_count": note_v2.proved_count,
        "total_count": note_v2.total_count,
        "code_image_sha256": hex_encode(&note_v2.code_image_sha256),
        "signer_pubkey": hex_encode(&note_v2.signer_pubkey),
        "receipt_sha256": hex_encode(&note_v2.receipt_sha256),
        "spec_sha256_prefix": hex_encode(&note_v2.spec_sha256_prefix),
    }))
}

pub fn run_sign_bin(opts: SignBinOpts) -> ExitCode {
    match sign_binary_file(&opts) {
        Ok(val) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&val).unwrap());
            } else {
                println!(
                    "cellproof sign-bin: SIGNED CPRF v2 PCE -> {} (level={}, image_sha256={}, pubkey={})",
                    val["output_path"].as_str().unwrap_or("?"),
                    val["assurance_level"].as_str().unwrap_or("?"),
                    val["code_image_sha256"].as_str().unwrap_or("?"),
                    val["signer_pubkey"].as_str().unwrap_or("?"),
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
                eprintln!("cellproof sign-bin: {err}");
            }
            ExitCode::from(1)
        }
    }
}

/// Fail-closed CellOS Loader exec-gate verification of an Ed25519-signed `CPRF` v2 binary
/// with multi-maintainer trust and Key Revocation List enforcement.
pub fn verify_binary_pce_file_with_revocation(
    binary: &Path,
    pubkey: &Path,
    revoked: Option<&Path>,
    require: Option<&str>,
    allow_partial: bool,
) -> Result<serde_json::Value, String> {
    let raw = std::fs::read(binary)
        .map_err(|e| format!("cannot read binary {}: {e}", binary.display()))?;
    let pks = read_trusted_pubkeys(pubkey)?;
    let root_guess = pubkey
        .parent()
        .and_then(Path::parent)
        .unwrap_or_else(|| Path::new("."));
    let revoked_pks = read_revoked_pubkeys(revoked, Some(pubkey), root_guess)?;
    let note = verify_pce_at_exec_with_revocation(&raw, &pks, &revoked_pks, require, allow_partial)
        .map_err(|e| format!("{}: {}", e.code, e.detail))?;
    Ok(serde_json::json!({
        "ok": true,
        "format": "cprf-v2-signed-pce",
        "pce_v2_verified": true,
        "assurance_level": note.assurance_level,
        "proved_count": note.proved_count,
        "total_count": note.total_count,
        "has_residuals": note.has_residuals,
        "code_image_sha256": hex_encode(&note.code_image_sha256),
        "signer_pubkey": hex_encode(&note.signer_pubkey),
        "receipt_sha256": hex_encode(&note.receipt_sha256),
        "spec_sha256_prefix": hex_encode(&note.spec_sha256_prefix),
    }))
}

/// Fail-closed CellOS Loader exec-gate verification of an Ed25519-signed `CPRF` v2 binary.
#[allow(dead_code)]
pub fn verify_binary_pce_file(
    binary: &Path,
    pubkey: &Path,
    require: Option<&str>,
    allow_partial: bool,
) -> Result<serde_json::Value, String> {
    verify_binary_pce_file_with_revocation(binary, pubkey, None, require, allow_partial)
}

pub fn run_verify_bin(opts: VerifyBinOpts) -> ExitCode {
    match verify_binary_pce_file_with_revocation(
        &opts.binary,
        &opts.pubkey,
        opts.revoked.as_deref(),
        opts.require.as_deref(),
        opts.allow_partial,
    ) {
        Ok(val) => {
            if opts.json {
                println!("{}", serde_json::to_string_pretty(&val).unwrap());
            } else {
                println!(
                    "cellproof verify-bin: OK CPRF v2 PCE (level={}, {}/{}, image_sha256={})",
                    val["assurance_level"].as_str().unwrap_or("?"),
                    val["proved_count"].as_u64().unwrap_or(0),
                    val["total_count"].as_u64().unwrap_or(0),
                    val["code_image_sha256"].as_str().unwrap_or("?"),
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
                eprintln!("cellproof verify-bin: {err}");
            }
            ExitCode::from(1)
        }
    }
}

/// Run `B1` (structural/hardening/CPRF) or `B1+B2` (when `opts.spec` is set) binary inspection
/// and return the structured JSON representation.
#[cfg_attr(not(feature = "mcp"), allow(dead_code))]
pub fn execute_inspect_bin(opts: &InspectBinOpts) -> Result<serde_json::Value, String> {
    let expected_target = match &opts.target {
        Some(t) => Some(TargetTriple::parse(t).map_err(String::from)?),
        None => None,
    };

    if let Some(spec_path) = &opts.spec {
        let fns = load_spec_toml(spec_path)
            .and_then(|d| d.resolved_functions(opts.function.as_deref()))?;
        let runner: Box<dyn CommandRunner> = match opts.runner.to_ascii_lowercase().as_str() {
            "local" => Box::new(LocalSandboxedRunner::new()),
            "wsl" => Box::new(WslRunner::new(None)),
            "docker" => Box::new(ContainerRunner::new(
                "docker",
                "cellproof-toolchains:latest",
            )),
            other => return Err(format!("unknown runner '{other}'")),
        };
        let mut all_results = Vec::new();
        let mut all_proved = true;
        for fspec in &fns {
            let contract = ContractSpec {
                function: fspec.function.clone(),
                params: fspec.params.clone(),
                requires_expr: fspec.requires.clone(),
                ensures_expr: fspec.ensures.clone(),
            };
            let res = verify_binary_b2_smt(
                runner.as_ref(),
                &opts.binary,
                &contract,
                &fspec.param_order,
                &fspec.return_type,
                opts.strict_spec,
                expected_target,
                &RunnerLimits::default(),
            );
            if res.status != AdapterStatus::Proved {
                all_proved = false;
            }
            all_results.push(res);
        }
        if all_results.len() == 1 {
            return serde_json::to_value(&all_results[0]).map_err(|e| e.to_string());
        }
        return Ok(serde_json::json!({
            "ok": all_proved,
            "functions": all_results,
        }));
    }

    let b1_opts = BinaryCheckOptions {
        expected_target,
        function_name: opts.function.clone(),
        require_hardening: opts.require_hardening,
    };
    let (dto, _ob) = verify_binary_b1(&opts.binary, &b1_opts)?;
    if opts.hunt {
        let hunt_rep = hunt_binary_file(
            &opts.binary,
            &BinaryHuntOptions {
                function_filter: opts.function.clone(),
                preferred_arch: expected_target.map(|t| t.arch),
                unwind: opts.unwind.clamp(1, 64),
                timeout_ms: 8_000,
            },
        )?;
        return Ok(serde_json::json!({
            "ok": hunt_rep.ok,
            "inspection": dto,
            "hunt": hunt_rep,
        }));
    }
    serde_json::to_value(&dto).map_err(|e| e.to_string())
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
        let fns = match load_spec_toml(spec_path)
            .and_then(|d| d.resolved_functions(opts.function.as_deref()))
        {
            Ok(f) => f,
            Err(e) => {
                eprintln!("cellproof inspect-bin: {e}");
                return ExitCode::from(1);
            }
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
        let mut all_results = Vec::new();
        let mut all_proved = true;
        for fspec in &fns {
            let contract = ContractSpec {
                function: fspec.function.clone(),
                params: fspec.params.clone(),
                requires_expr: fspec.requires.clone(),
                ensures_expr: fspec.ensures.clone(),
            };
            let res = verify_binary_b2_smt(
                runner.as_ref(),
                &opts.binary,
                &contract,
                &fspec.param_order,
                &fspec.return_type,
                opts.strict_spec,
                expected_target,
                &RunnerLimits::default(),
            );
            if res.status != AdapterStatus::Proved {
                all_proved = false;
            }
            all_results.push(res);
        }
        if opts.json {
            if all_results.len() == 1 {
                println!("{}", serde_json::to_string_pretty(&all_results[0]).unwrap());
            } else {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "ok": all_proved,
                        "functions": all_results,
                    }))
                    .unwrap()
                );
            }
        } else {
            for (fspec, res) in fns.iter().zip(all_results.iter()) {
                println!(
                    "cellproof inspect-bin (B1+B2) [{}]: verdict={:?} assurance={} tool={}",
                    fspec.function, res.status, res.assurance_level, res.verifier_tool
                );
                for cex in &res.counterexamples {
                    eprintln!(
                        "COUNTEREXAMPLE {}: {} inputs={:?}",
                        cex.function, cex.property_violated, cex.inputs
                    );
                }
            }
        }
        return if all_proved {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    let b1_opts = BinaryCheckOptions {
        expected_target,
        function_name: opts.function.clone(),
        require_hardening: opts.require_hardening,
    };
    match verify_binary_b1(&opts.binary, &b1_opts) {
        Ok((dto, _ob)) => {
            if opts.hunt {
                match hunt_binary_file(
                    &opts.binary,
                    &BinaryHuntOptions {
                        function_filter: opts.function,
                        preferred_arch: expected_target.map(|t| t.arch),
                        unwind: opts.unwind.clamp(1, 64),
                        timeout_ms: 8_000,
                    },
                ) {
                    Ok(hunt_rep) => {
                        if opts.json {
                            println!(
                                "{}",
                                serde_json::to_string_pretty(&serde_json::json!({
                                    "ok": hunt_rep.ok,
                                    "inspection": dto,
                                    "hunt": hunt_rep,
                                }))
                                .unwrap()
                            );
                        } else {
                            println!(
                                "cellproof inspect-bin (B1+Hunt): format={} arch={} abi={} functions={} verified_safe={} bugs_found={} inconclusive={} skipped={}",
                                dto.format,
                                dto.arch,
                                dto.abi,
                                hunt_rep.functions_analyzed,
                                hunt_rep.verified_safe,
                                hunt_rep.bugs_found,
                                hunt_rep.unwind_inconclusive,
                                hunt_rep.skipped_unsupported
                            );
                            for f in &hunt_rep.findings {
                                eprintln!(
                                    "[BUG] {}:{} `{}` ({}): {} inputs={:?}",
                                    f.file,
                                    f.line,
                                    f.function,
                                    f.bug_class,
                                    f.message,
                                    f.counterexample_inputs
                                );
                            }
                        }
                        return if hunt_rep.ok {
                            ExitCode::SUCCESS
                        } else {
                            ExitCode::from(1)
                        };
                    }
                    Err(err) => {
                        if opts.json {
                            println!(
                                "{}",
                                serde_json::to_string_pretty(
                                    &serde_json::json!({ "ok": false, "error": err })
                                )
                                .unwrap()
                            );
                        } else {
                            eprintln!("cellproof inspect-bin --hunt: {err}");
                        }
                        return ExitCode::from(1);
                    }
                }
            }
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
