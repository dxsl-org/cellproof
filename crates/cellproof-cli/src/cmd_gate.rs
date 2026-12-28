// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust Cross-Platform Spec-Guard & Receipt Gates (`cellproof gate`).
//!
//! Replaces bash/python3/find hook scripts so `PreToolUse`, `Stop`, and Git `pre-commit`
//! gates run identically from the single `cellproof` binary on Linux, macOS, Windows, and CellOS.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::cmd_lock::verify_lock_file;
use crate::cmd_receipt::check_receipt_target;

const PROTECTED_SEGMENTS: &[&str] = &[
    ".agents/specs",
    ".cellproof",
    ".git/hooks",
    ".claude",
    ".omy",
    ".opencode",
    ".cursor",
];

const WRITE_TOOLS: &[&str] = &[
    "write",
    "edit",
    "multiedit",
    "notebookedit",
    "fs_write",
    "fs_edit",
    "fs_edit_lines",
    "fs_patch",
    "fs_delete",
    "write_file",
    "edit_file",
    "code_run_apply",
    "patch",
    "delete_file",
];

const SHELL_TOOLS: &[&str] = &[
    "bash",
    "sh",
    "shell",
    "shell_exec",
    "run_command",
    "terminal",
    "exec",
    "powershell",
];

fn normalize_slashes(s: &str) -> String {
    s.replace('\\', "/")
}

fn contains_protected_segment(text: &str) -> bool {
    let norm = normalize_slashes(text);
    for seg in PROTECTED_SEGMENTS {
        if let Some(pos) = norm.find(seg) {
            let left_ok = pos == 0
                || matches!(
                    norm.as_bytes()[pos - 1],
                    b'/' | b' ' | b'\t' | b'"' | b'\'' | b'=' | b':' | b'('
                );
            let end = pos + seg.len();
            let right_ok = end == norm.len()
                || matches!(
                    norm.as_bytes()[end],
                    b'/' | b' ' | b'\t' | b'"' | b'\'' | b';' | b')' | b'\n' | b'\r'
                );
            if left_ok && right_ok {
                return true;
            }
        }
    }
    false
}

fn contains_shell_mutation(cmd: &str) -> bool {
    let lower = cmd.to_ascii_lowercase();
    if lower.contains('>')
        || lower.contains("sed -i")
        || lower.contains("python -c")
        || lower.contains("python3 -c")
        || lower.contains("cellproof lock-spec")
        || lower.contains("cellproof keygen")
        || lower.contains("cellproof infer-spec")
        || lower.contains("set-content")
        || lower.contains("out-file")
        || lower.contains("remove-item")
        || lower.contains("move-item")
        || lower.contains("copy-item")
    {
        return true;
    }
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '-') {
        if matches!(
            tok,
            "rm" | "mv" | "cp" | "tee" | "chmod" | "chown" | "truncate" | "dd" | "install" | "del"
        ) {
            return true;
        }
    }
    false
}

/// Evaluate a single PreToolUse JSON payload from any agent harness (Haily, Omy, Claude Code,
/// Codex, OpenCode, Cursor, Antigravity). Returns `Ok(())` when allowed or `Err(reason)` when blocked.
pub fn evaluate_pre_tool_payload(raw_json: &str) -> Result<(), String> {
    let trimmed = raw_json.trim();
    if trimmed.is_empty() {
        return Ok(());
    }
    let Ok(data) = serde_json::from_str::<serde_json::Value>(trimmed) else {
        return Ok(());
    };
    let tool = data
        .get("tool_name")
        .or_else(|| data.get("tool"))
        .or_else(|| data.get("name"))
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let inp = data
        .get("tool_input")
        .or_else(|| data.get("input"))
        .or_else(|| data.get("arguments"))
        .or_else(|| data.get("params"))
        .unwrap_or(&serde_json::Value::Null);

    let tool_lower = tool.to_ascii_lowercase();
    if WRITE_TOOLS.contains(&tool_lower.as_str()) {
        let path = inp
            .get("file_path")
            .or_else(|| inp.get("path"))
            .or_else(|| inp.get("Path"))
            .or_else(|| inp.get("target_file"))
            .and_then(|v| v.as_str())
            .unwrap_or("");
        if contains_protected_segment(path) {
            return Err(format!(
                "SpecGuardViolation: tool '{tool}' is blocked from modifying protected path '{path}'. Human maintainer must edit and sign specs via `cellproof lock-spec --sign`."
            ));
        }
    }

    if SHELL_TOOLS.contains(&tool_lower.as_str()) {
        let cmd = inp
            .get("command")
            .or_else(|| inp.get("CommandLine"))
            .or_else(|| inp.get("cmd"))
            .and_then(|v| v.as_str())
            .unwrap_or("");
        if contains_protected_segment(cmd) && contains_shell_mutation(cmd) {
            return Err(String::from(
                "SpecGuardViolation: shell command attempts to mutate protected specs/keys/hooks. Human maintainer must run `cellproof lock-spec --sign` directly.",
            ));
        }
    }
    Ok(())
}

pub fn run_gate_pre_tool() -> ExitCode {
    let mut raw = String::new();
    let _ = std::io::stdin().read_to_string(&mut raw);
    match evaluate_pre_tool_payload(&raw) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("{msg}");
            ExitCode::from(2)
        }
    }
}

fn collect_proof_receipts(dir: &Path, max_depth: usize, out: &mut Vec<PathBuf>) {
    if max_depth == 0 || !dir.is_dir() {
        return;
    }
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
            if matches!(name, "target" | ".git" | "node_modules") {
                continue;
            }
            if p.is_dir() {
                collect_proof_receipts(&p, max_depth - 1, out);
            } else if name.ends_with(".proof.json") {
                out.push(p);
            }
        }
    }
}

pub fn evaluate_stop_gate(
    root: &Path,
    lock: Option<&Path>,
    pubkey: Option<&Path>,
    receipts_dir: Option<&Path>,
    min_assurance: &str,
) -> Result<String, String> {
    let lock_path = lock
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".agents/specs/spec.lock"));
    if !lock_path.is_file() {
        return Ok(String::from(
            "CellProof Stop Gate: inactive (no signed spec.lock found)",
        ));
    }
    let pubkey_path = pubkey
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".cellproof/maintainer.pub"));
    if !pubkey_path.is_file() {
        return Err(format!(
            "STOP GATE REFUSED: {} exists but trusted maintainer pubkey {} is missing",
            lock_path.display(),
            pubkey_path.display()
        ));
    }

    verify_lock_file(&lock_path, Some(&pubkey_path), None, root)?;

    let r_dir = receipts_dir
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".agents/receipts"));
    let mut receipts = Vec::new();
    collect_proof_receipts(&r_dir, 6, &mut receipts);
    if receipts.is_empty() {
        return Err(format!(
            "STOP GATE REFUSED: signed {} exists but zero *.proof.json receipts found in {}",
            lock_path.display(),
            r_dir.display()
        ));
    }
    for rec in &receipts {
        check_receipt_target(
            rec,
            root,
            Some(&lock_path),
            Some(&pubkey_path),
            Some(min_assurance),
            false,
        )?;
    }
    Ok(format!(
        "CellProof Stop Gate: OK ({} fresh {}+ receipt(s) verified)",
        receipts.len(),
        min_assurance
    ))
}

pub fn run_gate_stop(
    root: PathBuf,
    lock: Option<PathBuf>,
    pubkey: Option<PathBuf>,
    receipts_dir: Option<PathBuf>,
    require: String,
) -> ExitCode {
    match evaluate_stop_gate(
        &root,
        lock.as_deref(),
        pubkey.as_deref(),
        receipts_dir.as_deref(),
        &require,
    ) {
        Ok(msg) => {
            println!("{msg}");
            ExitCode::SUCCESS
        }
        Err(err) => {
            eprintln!("{err}");
            ExitCode::from(1)
        }
    }
}

pub fn run_gate_pre_commit(root: PathBuf, require: String) -> ExitCode {
    let lock_path = root.join(".agents/specs/spec.lock");
    let pubkey_path = root.join(".cellproof/maintainer.pub");
    if lock_path.is_file() {
        if !pubkey_path.is_file() {
            eprintln!(
                "pre-commit REFUSED: {} exists without trusted {}",
                lock_path.display(),
                pubkey_path.display()
            );
            return ExitCode::from(1);
        }
        if let Err(e) = verify_lock_file(&lock_path, Some(&pubkey_path), None, &root) {
            eprintln!("pre-commit REFUSED: {e}");
            return ExitCode::from(1);
        }
    }
    let mut receipts = Vec::new();
    collect_proof_receipts(&root, 4, &mut receipts);
    for rec in &receipts {
        if let Err(e) = check_receipt_target(rec, &root, None, None, Some(&require), false) {
            eprintln!("pre-commit REFUSED ({}): {e}", rec.display());
            return ExitCode::from(1);
        }
    }
    println!(
        "CellProof pre-commit Gate: OK ({} receipt(s) checked)",
        receipts.len()
    );
    ExitCode::SUCCESS
}
