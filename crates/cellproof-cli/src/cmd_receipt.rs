// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof receipt`: verifies `ProofReceipt` JSON freshness, `.note.cellproof` ELF notes,
//! optional signed `spec.lock` binding, and minimum assurance levels (`V1..V4`).

use std::collections::BTreeMap;
use std::path::Path;
use std::process::ExitCode;

use cellproof_core::binary::{extract_binary_proof_note, inspect_binary, looks_like_binary};
use cellproof_core::pce::{extract_binary_pce_v2, verify_pce_at_exec_with_revocation, PceNoteV2};
use cellproof_core::receipt::{assurance_code, hex_encode, unpack_elf_note};
use cellproof_engine::freshness::{load_receipt, verify_receipt_freshness};

use crate::cmd_gate::{normalize_rel_to_root, spec_paths_match};
use crate::cmd_lock::{read_revoked_pubkeys, read_trusted_pubkeys, verify_lock_file};

fn ensure_prefix_in_lock(
    prefix: &[u8; 16],
    entries: &BTreeMap<String, String>,
    lock_path: &Path,
    label: &str,
) -> Result<(), String> {
    let prefix_hex = hex_encode(prefix);
    let matched = entries
        .values()
        .any(|sha| sha.to_ascii_lowercase().starts_with(&prefix_hex));
    if !matched {
        return Err(format!(
            "UnpinnedSpec: {label} spec_sha256_prefix ({prefix_hex}) is not pinned in {}",
            lock_path.display()
        ));
    }
    Ok(())
}

pub fn check_receipt_target(
    target: &Path,
    root: &Path,
    lock: Option<&Path>,
    pubkey: Option<&Path>,
    require: Option<&str>,
    allow_partial: bool,
) -> Result<serde_json::Value, String> {
    let locked_entries = match lock {
        Some(lock_p) => Some((lock_p, verify_lock_file(lock_p, pubkey, None, root)?)),
        None => None,
    };

    let raw_bytes =
        std::fs::read(target).map_err(|e| format!("cannot read {}: {e}", target.display()))?;

    // Check signed 192B `CPRF` v2 Proof-Carrying Executable attestation first
    if let Some(raw_v2) = extract_binary_pce_v2(&raw_bytes) {
        let default_pk = root.join(".cellproof/maintainer.pub");
        let effective_pk = pubkey.or_else(|| default_pk.is_file().then_some(default_pk.as_path()));
        if let Some(pk_path) = effective_pk {
            let pks = read_trusted_pubkeys(pk_path)?;
            let revoked = read_revoked_pubkeys(None, Some(pk_path), root)?;
            let note = verify_pce_at_exec_with_revocation(
                &raw_bytes,
                &pks,
                &revoked,
                require,
                allow_partial,
            )
            .map_err(|e| format!("{}: {}", e.code, e.detail))?;
            if let Some((lp, ref entries)) = locked_entries {
                ensure_prefix_in_lock(&note.spec_sha256_prefix, entries, lp, "CPRF v2 PCE")?;
            }
            return Ok(serde_json::json!({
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
            }));
        }
        if lock.is_some() {
            return Err(String::from(
                "MissingPubKey: cannot verify CPRF v2 PCE binary against spec.lock without --pubkey or .cellproof/maintainer.pub",
            ));
        }
        let note = PceNoteV2::unpack(&raw_v2).map_err(|e| e.to_string())?;
        if note.assurance_level == "PartialVerified" && !allow_partial {
            return Err(String::from(
                "PartialNotAdmitted: CPRF v2 note is PartialVerified and --allow-partial was not set",
            ));
        }
        if let Some(req) = require {
            let req_c = assurance_code(req).ok_or_else(|| format!("unknown --require {req}"))?;
            let got_c = assurance_code(note.assurance_level).unwrap_or(0);
            if got_c < req_c {
                return Err(format!(
                    "InsufficientAssurance: note level {} < required {req}",
                    note.assurance_level
                ));
            }
        }
        if let Some((lp, ref entries)) = locked_entries {
            ensure_prefix_in_lock(&note.spec_sha256_prefix, entries, lp, "CPRF v2 PCE")?;
        }
        return Ok(serde_json::json!({
            "ok": true,
            "format": "cprf-v2-signed-pce",
            "pce_v2_verified": false,
            "assurance_level": note.assurance_level,
            "proved_count": note.proved_count,
            "total_count": note.total_count,
            "has_residuals": note.has_residuals,
            "code_image_sha256": hex_encode(&note.code_image_sha256),
            "signer_pubkey": hex_encode(&note.signer_pubkey),
            "receipt_sha256": hex_encode(&note.receipt_sha256),
            "spec_sha256_prefix": hex_encode(&note.spec_sha256_prefix),
        }));
    }

    // Check raw 64B `CPRF` v1 note or ELF64 / PE32+ / Mach-O 64 binary containing embedded `CPRF`
    if let Some(note) = extract_binary_proof_note(&raw_bytes) {
        return check_binary_note(
            &note,
            require,
            allow_partial,
            locked_entries.as_ref().map(|(lp, e)| (*lp, e)),
        );
    }
    if looks_like_binary(&raw_bytes) {
        let fmt = inspect_binary(&raw_bytes)
            .map(|i| i.format.as_str())
            .unwrap_or("binary");
        return Err(format!(
            "binary ({fmt}) has no embedded CellProof CPRF proof note"
        ));
    }

    // JSON ProofReceipt
    let receipt = load_receipt(target).map_err(|e| e.to_string())?;
    verify_receipt_freshness(&receipt, root, require, allow_partial).map_err(|e| e.to_string())?;
    if let Some((lp, ref entries)) = locked_entries {
        let rec_spec = normalize_rel_to_root(&receipt.spec_path, root);
        let pinned = entries.iter().any(|(locked_spec, locked_sha)| {
            locked_sha.eq_ignore_ascii_case(&receipt.spec_sha256)
                && spec_paths_match(&rec_spec, &normalize_rel_to_root(locked_spec, root))
        });
        if !pinned {
            return Err(format!(
                "UnpinnedSpec: receipt spec '{}' ({}) is not pinned in {}",
                receipt.spec_path,
                receipt.spec_sha256,
                lp.display()
            ));
        }
    }
    Ok(serde_json::json!({
        "ok": true,
        "target_name": receipt.target_name,
        "language": receipt.language,
        "assurance_level": receipt.assurance_level,
        "proved_count": receipt.proved_count,
        "total_count": receipt.total_count,
        "verified_ratio": receipt.verified_ratio,
        "receipt_sha256": receipt.receipt_sha256(),
        "residual_count": receipt.residual_assumptions.len(),
    }))
}

fn check_binary_note(
    note: &[u8],
    require: Option<&str>,
    allow_partial: bool,
    locked_entries: Option<(&Path, &BTreeMap<String, String>)>,
) -> Result<serde_json::Value, String> {
    let summary = unpack_elf_note(note).map_err(|e| e.to_string())?;
    if summary.assurance_level == "PartialVerified" && !allow_partial {
        return Err(String::from(
            "PartialNotAdmitted: ELF note is PartialVerified and --allow-partial was not set",
        ));
    }
    if let Some(req) = require {
        let req_c = assurance_code(req).ok_or_else(|| format!("unknown --require {req}"))?;
        let got_c = assurance_code(summary.assurance_level).unwrap_or(0);
        if got_c < req_c {
            return Err(format!(
                "InsufficientAssurance: note level {} < required {req}",
                summary.assurance_level
            ));
        }
    }
    if let Some((lp, entries)) = locked_entries {
        ensure_prefix_in_lock(&summary.spec_sha256_prefix, entries, lp, "CPRF v1 note")?;
    }
    Ok(serde_json::json!({
        "ok": true,
        "format": "elf-note-cprf-v1",
        "assurance_level": summary.assurance_level,
        "proved_count": summary.proved_count,
        "total_count": summary.total_count,
        "has_residuals": summary.has_residuals,
        "receipt_sha256": hex_encode(&summary.receipt_sha256),
        "spec_sha256_prefix": hex_encode(&summary.spec_sha256_prefix),
    }))
}

pub fn run_receipt(
    target: &Path,
    root: &Path,
    lock: Option<&Path>,
    pubkey: Option<&Path>,
    require: Option<&str>,
    allow_partial: bool,
    as_json: bool,
) -> ExitCode {
    match check_receipt_target(target, root, lock, pubkey, require, allow_partial) {
        Ok(val) => {
            if as_json {
                println!("{}", serde_json::to_string_pretty(&val).unwrap());
            } else {
                println!(
                    "cellproof receipt: OK (level={}, {}/{})",
                    val["assurance_level"].as_str().unwrap_or("?"),
                    val["proved_count"].as_u64().unwrap_or(0),
                    val["total_count"].as_u64().unwrap_or(0),
                );
            }
            ExitCode::SUCCESS
        }
        Err(err) => {
            if as_json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({
                        "ok": false,
                        "error": err,
                    }))
                    .unwrap()
                );
            } else {
                eprintln!("cellproof receipt: {err}");
            }
            ExitCode::from(1)
        }
    }
}
