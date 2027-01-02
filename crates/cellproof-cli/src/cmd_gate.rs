// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure Safe-Rust Cross-Platform Spec-Guard & Receipt Gates (`cellproof gate`).
//!
//! Replaces bash/python3/find hook scripts so `PreToolUse`, `Stop`, and Git `pre-commit`
//! gates run identically from the single `cellproof` binary on Linux, macOS, Windows, and CellOS.

use std::collections::{BTreeMap, BTreeSet};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use cellproof_engine::freshness::load_receipt;

use crate::cmd_lock::verify_lock_file_with_policy;
use crate::cmd_receipt::check_receipt_target;

const PROTECTED_SEGMENTS: &[&str] = &[
    ".agents/specs",
    ".agents/hooks",
    ".cellproof",
    "cellproof.toml",
    ".git/hooks",
    ".git/config",
    ".claude",
    ".omy",
    ".opencode",
    ".cursor",
];

const WRITE_TOOLS: &[&str] = &[
    "write",
    "edit",
    "multiedit",
    "multi_edit",
    "notebookedit",
    "fs_write",
    "fs_edit",
    "fs_edit_lines",
    "fs_patch",
    "fs_delete",
    "write_file",
    "edit_file",
    "create_file",
    "replace_file_content",
    "multi_replace_file_content",
    "str_replace_editor",
    "str_replace_based_edit_tool",
    "code_run_apply",
    "patch",
    "apply_patch",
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

/// Lexically collapse `.` and `..` segments in a path string so bypasses like
/// `.agents/./specs/a.toml` or `src/../.agents/specs/a.toml` normalize to `.agents/specs/a.toml`.
fn normalize_lexical_path(raw: &str) -> String {
    let norm = normalize_slashes(raw.trim());
    let leading_slash = norm.starts_with('/');
    let mut parts: Vec<&str> = Vec::new();
    for seg in norm.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            if let Some(&last) = parts.last() {
                if last != ".." {
                    parts.pop();
                    continue;
                }
            }
            if !leading_slash {
                parts.push("..");
            }
        } else {
            parts.push(seg);
        }
    }
    let joined = parts.join("/");
    if leading_slash {
        format!("/{joined}")
    } else {
        joined
    }
}

fn has_protected_segment_direct(norm: &str) -> bool {
    for seg in PROTECTED_SEGMENTS {
        let mut search_from = 0usize;
        while let Some(rel_pos) = norm[search_from..].find(seg) {
            let pos = search_from + rel_pos;
            let left_ok = pos == 0
                || matches!(
                    norm.as_bytes()[pos - 1],
                    b'/' | b' ' | b'\t' | b'"' | b'\'' | b'=' | b':' | b'('
                );
            let end = pos + seg.len();
            let right_ok = end == norm.len()
                || matches!(
                    norm.as_bytes()[end],
                    b'/' | b' ' | b'\t' | b'"' | b'\'' | b';' | b')' | b'\n' | b'\r' | b','
                );
            if left_ok && right_ok {
                return true;
            }
            search_from = pos + 1;
        }
    }
    false
}

fn contains_protected_segment(text: &str) -> bool {
    let norm = normalize_slashes(text);
    if has_protected_segment_direct(&norm) {
        return true;
    }
    let lex_whole = normalize_lexical_path(&norm);
    if has_protected_segment_direct(&lex_whole) {
        return true;
    }
    for tok in norm.split(|c: char| {
        c.is_whitespace() || matches!(c, '"' | '\'' | '=' | ':' | ';' | '(' | ')' | ',')
    }) {
        if tok.is_empty() {
            continue;
        }
        let lex = normalize_lexical_path(tok);
        if has_protected_segment_direct(&lex) {
            return true;
        }
    }
    false
}

fn is_write_or_patch_tool(tool_lower: &str) -> bool {
    if WRITE_TOOLS.contains(&tool_lower) {
        return true;
    }
    let looks_mut = tool_lower.contains("write")
        || tool_lower.contains("edit")
        || tool_lower.contains("patch")
        || tool_lower.contains("delete")
        || tool_lower.contains("replace");
    let looks_read = tool_lower.contains("read")
        || tool_lower.contains("view")
        || tool_lower.contains("search")
        || tool_lower.contains("grep")
        || tool_lower.contains("glob")
        || tool_lower.contains("list");
    looks_mut && !looks_read
}

fn is_path_key(key_lower: &str) -> bool {
    matches!(
        key_lower,
        "file_path"
            | "path"
            | "target_file"
            | "target"
            | "file"
            | "filename"
            | "destination"
            | "dest"
            | "old_path"
            | "new_path"
            | "source_file"
            | "notebook_path"
    )
}

fn is_patch_body_key(key_lower: &str) -> bool {
    matches!(key_lower, "patch" | "diff" | "input" | "patch_text")
}

/// Inspect unified diff / `apply_patch` headers (`+++ b/...`, `--- a/...`, `*** Update File: ...`,
/// `*** Add File: ...`, `*** Delete File: ...`, `*** Move to: ...`) for protected paths.
fn extract_patch_header_paths(patch_text: &str, out: &mut Vec<String>) {
    for line in patch_text.lines() {
        let trimmed = line.trim();
        for prefix in [
            "+++ ",
            "--- ",
            "*** Update File:",
            "*** Add File:",
            "*** Delete File:",
            "*** Move to:",
            "diff --git ",
            "rename to ",
            "rename from ",
        ] {
            if let Some(rest) = trimmed.strip_prefix(prefix) {
                out.push(rest.trim().to_string());
            }
        }
    }
}

/// Recursively collect every candidate target path from a write/edit/patch tool's JSON input
/// (handling top-level `file_path`, nested `edits: [...]` arrays, `files: [...]`, and
/// `apply_patch` / unified diff payloads without false-positiving on plain documentation content).
fn collect_mutated_paths(val: &serde_json::Value, is_patch_tool: bool, out: &mut Vec<String>) {
    match val {
        serde_json::Value::Object(map) => {
            for (k, v) in map {
                let kl = k.to_ascii_lowercase();
                if is_path_key(&kl) {
                    if let Some(s) = v.as_str() {
                        out.push(s.to_string());
                    } else {
                        collect_mutated_paths(v, is_patch_tool, out);
                    }
                } else if kl == "files" || kl == "paths" {
                    if let Some(arr) = v.as_array() {
                        for item in arr {
                            if let Some(s) = item.as_str() {
                                out.push(s.to_string());
                            } else {
                                collect_mutated_paths(item, is_patch_tool, out);
                            }
                        }
                    } else if let Some(obj) = v.as_object() {
                        for (fk, fv) in obj {
                            out.push(fk.clone());
                            collect_mutated_paths(fv, is_patch_tool, out);
                        }
                    }
                } else if is_patch_body_key(&kl) || (is_patch_tool && v.is_string()) {
                    if let Some(s) = v.as_str() {
                        extract_patch_header_paths(s, out);
                    }
                } else if v.is_array() || v.is_object() {
                    collect_mutated_paths(v, is_patch_tool, out);
                }
            }
        }
        serde_json::Value::Array(arr) => {
            for item in arr {
                collect_mutated_paths(item, is_patch_tool, out);
            }
        }
        serde_json::Value::String(s) if is_patch_tool => {
            extract_patch_header_paths(s, out);
        }
        _ => {}
    }
}

fn contains_shell_mutation(cmd: &str) -> bool {
    let lower = cmd.to_ascii_lowercase();
    if lower.contains('>')
        || lower.contains("sed -i")
        || lower.contains("python -c")
        || lower.contains("python3 -c")
        || lower.contains("ruby -e")
        || lower.contains("node -e")
        || lower.contains("git checkout")
        || lower.contains("git restore")
        || lower.contains("git reset")
        || lower.contains("git clean")
        || lower.contains("git apply")
        || lower.contains("curl -o")
        || lower.contains("wget -o")
        || lower.contains("cellproof lock-spec")
        || lower.contains("cellproof keygen")
        || lower.contains("cellproof revoke-key")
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
            "rm" | "mv"
                | "cp"
                | "tee"
                | "chmod"
                | "chown"
                | "truncate"
                | "dd"
                | "install"
                | "del"
                | "patch"
                | "perl"
                | "ln"
                | "tar"
                | "unzip"
                | "rsync"
        ) {
            return true;
        }
    }
    false
}

/// Resolve symlinks on existing paths or their nearest existing ancestor so writes through
/// a symlink into protected directories (e.g. `src/link -> ../.agents/specs/foo.spec.toml`)
/// are caught by `contains_protected_segment`.
fn resolve_candidate_with_symlinks(raw_path: &str) -> Option<String> {
    let p = Path::new(raw_path);
    if p.exists() {
        return std::fs::canonicalize(p)
            .ok()
            .map(|c| c.to_string_lossy().replace('\\', "/"));
    }
    let mut tail = Vec::new();
    let mut cur = p;
    while let Some(parent) = cur.parent() {
        if let Some(name) = cur.file_name() {
            tail.push(name.to_os_string());
        }
        if !parent.as_os_str().is_empty() && parent.exists() {
            if let Ok(mut canon) = std::fs::canonicalize(parent) {
                for seg in tail.into_iter().rev() {
                    canon.push(seg);
                }
                return Some(canon.to_string_lossy().replace('\\', "/"));
            }
            break;
        }
        cur = parent;
    }
    None
}

/// Evaluate a single PreToolUse JSON payload from any agent harness (Haily, Omy, Claude Code,
/// Codex, OpenCode, Cursor, Antigravity). Returns `Ok(())` when allowed or `Err(reason)` when blocked.
pub fn evaluate_pre_tool_payload(raw_json: &str) -> Result<(), String> {
    let trimmed = raw_json.trim();
    if trimmed.is_empty() {
        return Ok(());
    }
    let data = serde_json::from_str::<serde_json::Value>(trimmed).map_err(|e| {
        format!(
            "SpecGuardViolation: malformed non-empty PreToolUse JSON payload (fail-closed): {e}"
        )
    })?;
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
    if is_write_or_patch_tool(&tool_lower) {
        let is_patch = tool_lower.contains("patch");
        let mut paths = Vec::new();
        collect_mutated_paths(inp, is_patch, &mut paths);
        for path in paths {
            let resolved_protected = resolve_candidate_with_symlinks(&path)
                .is_some_and(|resolved| contains_protected_segment(&resolved));
            if contains_protected_segment(&path) || resolved_protected {
                return Err(format!(
                    "SpecGuardViolation: tool '{tool}' is blocked from modifying protected path '{path}'. Human maintainer must edit and sign specs via `cellproof lock-spec --sign`."
                ));
            }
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

pub(crate) fn normalize_rel_to_root(raw_path: &str, root: &Path) -> String {
    let root_norm = normalize_lexical_path(&root.to_string_lossy());
    let p_norm = normalize_lexical_path(raw_path);
    if !root_norm.is_empty() && root_norm != "." {
        let prefix = format!("{}/", root_norm.trim_end_matches('/'));
        if let Some(rest) = p_norm.strip_prefix(&prefix) {
            return rest.to_string();
        }
    }
    p_norm.trim_start_matches("./").to_string()
}

pub(crate) fn spec_paths_match(a: &str, b: &str) -> bool {
    a == b || a.ends_with(&format!("/{b}")) || b.ends_with(&format!("/{a}"))
}

fn verify_all_locked_specs_covered(
    root: &Path,
    lock_path: &Path,
    pubkey_path: &Path,
    receipts: &[PathBuf],
    locked_entries: &BTreeMap<String, String>,
    min_assurance: &str,
) -> Result<usize, String> {
    if receipts.is_empty() {
        return Err(format!(
            "SpecCoverageGap: signed {} locks {} spec(s) but zero *.proof.json receipts were found",
            lock_path.display(),
            locked_entries.len()
        ));
    }

    let mut seen_paths = BTreeSet::new();
    let mut covered: Vec<(String, String)> = Vec::new();
    for rec in receipts {
        let key = normalize_lexical_path(&rec.to_string_lossy());
        if !seen_paths.insert(key) {
            continue;
        }
        check_receipt_target(
            rec,
            root,
            Some(lock_path),
            Some(pubkey_path),
            Some(min_assurance),
            false,
        )?;
        let loaded =
            load_receipt(rec).map_err(|e| format!("load receipt {}: {e}", rec.display()))?;
        covered.push((
            normalize_rel_to_root(&loaded.spec_path, root),
            loaded.spec_sha256.to_ascii_lowercase(),
        ));
    }

    for (locked_spec, locked_sha) in locked_entries {
        let norm_locked = normalize_rel_to_root(locked_spec, root);
        let expected_sha = locked_sha.to_ascii_lowercase();
        let is_covered = covered.iter().any(|(rec_spec, rec_sha)| {
            rec_sha == &expected_sha && spec_paths_match(rec_spec, &norm_locked)
        });
        if !is_covered {
            return Err(format!(
                "SpecCoverageGap: locked spec '{locked_spec}' has no fresh {min_assurance}+ ProofReceipt"
            ));
        }
    }

    Ok(covered.len())
}

fn read_workspace_lock_threshold(root: &Path) -> usize {
    let manifest_path = root.join("cellproof.toml");
    let Ok(text) = std::fs::read_to_string(&manifest_path) else {
        return 1;
    };
    let Ok(val) = toml::from_str::<toml::Value>(&text) else {
        return 1;
    };
    val.get("workspace")
        .and_then(|w| w.get("threshold"))
        .and_then(toml::Value::as_integer)
        .and_then(|n| usize::try_from(n).ok())
        .map(|n| n.max(1))
        .unwrap_or(1)
}

fn check_tracked_trust_root_clean(root: &Path) -> Result<(), String> {
    if !root.join(".git").exists() {
        return Ok(());
    }
    let Ok(out) = std::process::Command::new("git")
        .args([
            "-C",
            &root.to_string_lossy(),
            "status",
            "--porcelain",
            "--",
            ".cellproof/maintainer.pub",
            ".cellproof/revoked.pub",
            "cellproof.toml",
        ])
        .output()
    else {
        return Ok(());
    };
    if !out.status.success() {
        return Ok(());
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let dirty: Vec<&str> = stdout
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with("??"))
        .collect();
    if !dirty.is_empty() {
        return Err(format!(
            "STOP GATE REFUSED: SpecGuardViolation: tracked trust-root file(s) modified in working tree: {}",
            dirty.join("; ")
        ));
    }
    Ok(())
}

pub fn evaluate_stop_gate(
    root: &Path,
    lock: Option<&Path>,
    pubkey: Option<&Path>,
    receipts_dir: Option<&Path>,
    min_assurance: &str,
) -> Result<String, String> {
    check_tracked_trust_root_clean(root)?;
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

    let threshold = read_workspace_lock_threshold(root);
    let locked_entries =
        verify_lock_file_with_policy(&lock_path, Some(&pubkey_path), None, None, threshold, root)?;

    let r_dir = receipts_dir
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".agents/receipts"));
    let mut receipts = Vec::new();
    collect_proof_receipts(&r_dir, 6, &mut receipts);
    let verified_count = verify_all_locked_specs_covered(
        root,
        &lock_path,
        &pubkey_path,
        &receipts,
        &locked_entries,
        min_assurance,
    )
    .map_err(|e| format!("STOP GATE REFUSED: {e}"))?;

    Ok(format!(
        "CellProof Stop Gate: OK ({verified_count} fresh {min_assurance}+ receipt(s) covering all {} locked spec(s))",
        locked_entries.len()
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

pub fn evaluate_pre_commit_gate(root: &Path, require: &str) -> Result<String, String> {
    let lock_path = root.join(".agents/specs/spec.lock");
    let pubkey_path = root.join(".cellproof/maintainer.pub");
    let mut receipts = Vec::new();
    collect_proof_receipts(&root.join(".agents/receipts"), 6, &mut receipts);
    collect_proof_receipts(root, 4, &mut receipts);

    if lock_path.is_file() {
        if !pubkey_path.is_file() {
            return Err(format!(
                "pre-commit REFUSED: {} exists without trusted {}",
                lock_path.display(),
                pubkey_path.display()
            ));
        }
        let threshold = read_workspace_lock_threshold(root);
        let locked_entries = verify_lock_file_with_policy(
            &lock_path,
            Some(&pubkey_path),
            None,
            None,
            threshold,
            root,
        )
        .map_err(|e| format!("pre-commit REFUSED: {e}"))?;
        let count = verify_all_locked_specs_covered(
            root,
            &lock_path,
            &pubkey_path,
            &receipts,
            &locked_entries,
            require,
        )
        .map_err(|e| format!("pre-commit REFUSED: {e}"))?;
        return Ok(format!(
            "CellProof pre-commit Gate: OK ({count} receipt(s) covering all {} locked spec(s))",
            locked_entries.len()
        ));
    }

    let mut seen = BTreeSet::new();
    let mut checked = 0usize;
    for rec in &receipts {
        let key = normalize_lexical_path(&rec.to_string_lossy());
        if !seen.insert(key) {
            continue;
        }
        check_receipt_target(rec, root, None, None, Some(require), false)
            .map_err(|e| format!("pre-commit REFUSED ({}): {e}", rec.display()))?;
        checked += 1;
    }
    Ok(format!(
        "CellProof pre-commit Gate: OK ({checked} receipt(s) checked)"
    ))
}

pub fn run_gate_pre_commit(root: PathBuf, require: String) -> ExitCode {
    match evaluate_pre_commit_gate(&root, &require) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use cellproof_core::receipt::{hex_encode, ObligationRecord, ProofReceipt};
    use cellproof_core::spec_guard::SignedSpecLock;
    use cellproof_engine::freshness::{compute_closure_digest, sha256_file};

    #[test]
    fn pre_tool_blocks_lexical_traversal_multiedit_patch_diff_and_git_checkout() {
        // Lexical traversal bypasses
        assert!(evaluate_pre_tool_payload(
            r#"{"tool_name":"Write","tool_input":{"file_path":".agents/./specs/a.spec.toml","content":"x"}}"#
        )
        .is_err());
        assert!(evaluate_pre_tool_payload(
            r#"{"tool_name":"Edit","tool_input":{"file_path":"src/../.agents/specs/a.spec.toml"}}"#
        )
        .is_err());
        // MultiEdit nested edits array
        assert!(evaluate_pre_tool_payload(
            r#"{"tool_name":"MultiEdit","tool_input":{"edits":[{"file_path":"src/lib.rs","old":"a","new":"b"},{"file_path":"src/../.agents/specs/foo.spec.toml","old":"a","new":"b"}]}}"#
        )
        .is_err());
        // apply_patch unified diff body
        assert!(evaluate_pre_tool_payload(
            r#"{"tool_name":"apply_patch","tool_input":{"patch":"--- a/.agents/specs/foo.spec.toml\n+++ b/.agents/specs/foo.spec.toml\n@@ -1 +1 @@\n-a\n+b\n"}}"#
        )
        .is_err());
        // Shell git checkout / perl -i / tar targeting protected specs
        assert!(evaluate_pre_tool_payload(
            r#"{"tool_name":"Bash","tool_input":{"command":"git checkout -- .agents/specs/foo.spec.toml"}}"#
        )
        .is_err());
        assert!(evaluate_pre_tool_payload(
            r#"{"tool_name":"Bash","tool_input":{"command":"perl -pi -e 's/a/b/' .agents/./specs/foo.spec.toml"}}"#
        )
        .is_err());
        // Plain doc edit mentioning .agents/specs inside content MUST still be allowed (no false positive!)
        assert!(evaluate_pre_tool_payload(
            r#"{"tool_name":"Write","tool_input":{"file_path":"README.md","content":"Verify .agents/specs/foo.spec.toml with cellproof"}}"#
        )
        .is_ok());
    }

    #[test]
    fn stop_and_pre_commit_gates_enforce_one_to_one_locked_spec_coverage() {
        let tmp = tempfile::tempdir().unwrap();
        let specs = tmp.path().join(".agents/specs");
        let receipts = tmp.path().join(".agents/receipts");
        let cfg = tmp.path().join(".cellproof");
        let src_dir = tmp.path().join("src");
        std::fs::create_dir_all(&specs).unwrap();
        std::fs::create_dir_all(&receipts).unwrap();
        std::fs::create_dir_all(&cfg).unwrap();
        std::fs::create_dir_all(&src_dir).unwrap();

        let src_a = src_dir.join("a.py");
        let src_b = src_dir.join("b.py");
        std::fs::write(&src_a, "def f(x: int) -> int:\n    return x + 1\n").unwrap();
        std::fs::write(&src_b, "def g(x: int) -> int:\n    return x + 2\n").unwrap();

        let spec_a = specs.join("a.spec.toml");
        let spec_b = specs.join("b.spec.toml");
        std::fs::write(&spec_a, "function = \"f\"\n").unwrap();
        std::fs::write(&spec_b, "function = \"g\"\n").unwrap();

        let seed = [0x42u8; 32];
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        let pk = sk.verifying_key().to_bytes();
        std::fs::write(cfg.join("maintainer.pub"), format!("{}\n", hex_encode(&pk))).unwrap();

        let mut entries = BTreeMap::new();
        entries.insert(
            String::from(".agents/specs/a.spec.toml"),
            sha256_file(&spec_a).unwrap(),
        );
        entries.insert(
            String::from(".agents/specs/b.spec.toml"),
            sha256_file(&spec_b).unwrap(),
        );
        let lock = SignedSpecLock::sign_ed25519(entries, &sk);
        std::fs::write(specs.join("spec.lock"), lock.format()).unwrap();

        let mk_receipt = |src: &Path, spec: &Path, spec_rel: &str, name: &str| {
            let (file_map, closure) = compute_closure_digest(tmp.path(), &[src]).unwrap();
            ProofReceipt {
                anticheat_passed: true,
                artifact_path: None,
                artifact_sha256: None,
                assurance_level: String::from("V2"),
                language: String::from("python"),
                obligations: vec![
                    ObligationRecord {
                        detail: String::new(),
                        elapsed_ms: 1,
                        function: String::from(name),
                        kind: String::from("vacuity_sat"),
                        obligation_id: format!("{name}::vacuity_sat"),
                        solver: String::from("cellproof-qfbv-cdcl"),
                        status: String::from("Proved"),
                    },
                    ObligationRecord {
                        detail: String::new(),
                        elapsed_ms: 1,
                        function: String::from(name),
                        kind: String::from("contract"),
                        obligation_id: format!("{name}::contract"),
                        solver: String::from("cellproof-source-qfbv"),
                        status: String::from("Proved"),
                    },
                ],
                proved_count: 2,
                residual_assumptions: Vec::new(),
                schema_version: 1,
                smt_seed: 42,
                source_closure_sha256: closure,
                source_files: file_map,
                spec_path: String::from(spec_rel),
                spec_sha256: sha256_file(spec).unwrap(),
                target_name: String::from(name),
                total_count: 2,
                vacuity_passed: true,
                verified_ratio: 1.0,
                verifier_tool: String::from("cellproof-source-qfbv"),
                verifier_version: String::from("0.8"),
            }
        };

        // 0 receipts -> both Stop and pre-commit MUST refuse with SpecCoverageGap
        assert!(evaluate_stop_gate(tmp.path(), None, None, None, "V2")
            .unwrap_err()
            .contains("SpecCoverageGap"));
        assert!(evaluate_pre_commit_gate(tmp.path(), "V2")
            .unwrap_err()
            .contains("SpecCoverageGap"));

        // Only 1 of 2 locked specs has a receipt -> MUST STILL refuse with SpecCoverageGap!
        std::fs::write(
            receipts.join("a.proof.json"),
            mk_receipt(&src_a, &spec_a, ".agents/specs/a.spec.toml", "f")
                .to_pretty_json()
                .unwrap(),
        )
        .unwrap();
        let err_stop = evaluate_stop_gate(tmp.path(), None, None, None, "V2").unwrap_err();
        assert!(
            err_stop.contains("SpecCoverageGap") && err_stop.contains("b.spec.toml"),
            "unexpected stop err: {err_stop}"
        );
        let err_pc = evaluate_pre_commit_gate(tmp.path(), "V2").unwrap_err();
        assert!(
            err_pc.contains("SpecCoverageGap") && err_pc.contains("b.spec.toml"),
            "unexpected pre-commit err: {err_pc}"
        );

        // Once 2nd locked spec also has a fresh receipt -> BOTH gates pass!
        std::fs::write(
            receipts.join("b.proof.json"),
            mk_receipt(&src_b, &spec_b, ".agents/specs/b.spec.toml", "g")
                .to_pretty_json()
                .unwrap(),
        )
        .unwrap();
        let ok_stop = evaluate_stop_gate(tmp.path(), None, None, None, "V2").unwrap();
        assert!(ok_stop.contains("covering all 2 locked spec(s)"));
        let ok_pc = evaluate_pre_commit_gate(tmp.path(), "V2").unwrap();
        assert!(ok_pc.contains("covering all 2 locked spec(s)"));
    }
}
