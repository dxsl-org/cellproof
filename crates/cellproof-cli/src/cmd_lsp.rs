// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof lsp`: Zero-dependency Pure Safe-Rust (`#![forbid(unsafe_code)]`) Language Server
//! Protocol (LSP 3.17) stdio server for instant `< 1 ms` Anti-Cheat, Subset, Spec Vacuity/WeakSpec
//! diagnostics, and live Contract/ProofReceipt Hover cards in VS Code, Neovim, Zed, and Helix.

use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use cellproof_core::anticheat::{scan_source, ScanOptions};
use cellproof_core::receipt::sha256_hex;
use cellproof_core::spec_guard::SignedSpecLock;
use cellproof_core::subsets::check_language_subset;
use cellproof_core::vacuity_ast::{check_contract_non_vacuous, parse_predicate, ContractSpec};
use cellproof_engine::freshness::{load_receipt, verify_receipt_freshness};
use cellproof_engine::mutation_sanity::WeakSpecVerdict;
use cellproof_engine::qfbv_solver::{check_contract_non_vacuous_qfbv, check_weak_spec_qfbv};
use cellproof_engine::runner::RunnerLimits;
use serde_json::{json, Value};

use crate::cmd_scan::infer_language;
use crate::cmd_verify::{load_spec_toml, SpecTomlDoc};

const MAX_LSP_HEADER_LINE_BYTES: usize = 4096;
const MAX_LSP_HEADERS: usize = 32;
const MAX_LSP_BODY_BYTES: usize = 8 * 1024 * 1024;

fn percent_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            let hex = &s[i + 1..i + 3];
            if let Ok(v) = u8::from_str_radix(hex, 16) {
                out.push(v);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Convert a `file://` LSP document URI into a filesystem `PathBuf`.
pub fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri
        .strip_prefix("file://localhost")
        .or_else(|| uri.strip_prefix("file://"))?;
    let decoded = percent_decode(rest);
    // Windows drive URI: `/C:/path/to/file` -> `C:/path/to/file`
    let b = decoded.as_bytes();
    if b.len() >= 3 && b[0] == b'/' && b[1].is_ascii_alphabetic() && b[2] == b':' {
        Some(PathBuf::from(&decoded[1..]))
    } else {
        Some(PathBuf::from(decoded))
    }
}

fn read_bounded_line<R: BufRead>(reader: &mut R, limit: usize) -> Result<Option<String>, String> {
    let mut buf = Vec::new();
    loop {
        let avail = reader
            .fill_buf()
            .map_err(|e| format!("LSP read error: {e}"))?;
        if avail.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            return Ok(Some(String::from_utf8_lossy(&buf).into_owned()));
        }
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let take = pos + 1;
            if buf.len().saturating_add(take) > limit {
                return Err(String::from("LSP header line exceeded maximum length"));
            }
            buf.extend_from_slice(&avail[..take]);
            reader.consume(take);
            return Ok(Some(String::from_utf8_lossy(&buf).into_owned()));
        }
        if buf.len().saturating_add(avail.len()) > limit {
            return Err(String::from("LSP header line exceeded maximum length"));
        }
        buf.extend_from_slice(avail);
        let n = avail.len();
        reader.consume(n);
    }
}

/// Read one `Content-Length`-framed JSON-RPC 2.0 message from `reader`.
/// Returns `Ok(None)` on clean EOF before any headers.
pub fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    let mut content_length: Option<usize> = None;
    let mut header_count = 0usize;

    loop {
        let Some(line) = read_bounded_line(reader, MAX_LSP_HEADER_LINE_BYTES)? else {
            if header_count == 0 {
                return Ok(None);
            }
            return Err(String::from("unexpected EOF in LSP headers"));
        };
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        header_count += 1;
        if header_count > MAX_LSP_HEADERS {
            return Err(String::from("too many LSP headers"));
        }
        if let Some((name, val)) = trimmed.split_once(':') {
            if name.trim().eq_ignore_ascii_case("Content-Length") {
                let len = val
                    .trim()
                    .parse::<usize>()
                    .map_err(|_| format!("invalid Content-Length '{}'", val.trim()))?;
                if len > MAX_LSP_BODY_BYTES {
                    return Err(format!(
                        "LSP payload size {len} exceeds limit {MAX_LSP_BODY_BYTES}"
                    ));
                }
                content_length = Some(len);
            }
        }
    }

    let len = content_length.ok_or_else(|| String::from("missing Content-Length header"))?;
    let mut body = vec![0u8; len];
    reader
        .read_exact(&mut body)
        .map_err(|e| format!("failed to read LSP body ({len} bytes): {e}"))?;
    let val: Value =
        serde_json::from_slice(&body).map_err(|e| format!("malformed LSP JSON body: {e}"))?;
    Ok(Some(val))
}

/// Write one `Content-Length`-framed JSON-RPC 2.0 message to `writer`.
pub fn write_lsp_message<W: Write>(writer: &mut W, msg: &Value) -> Result<(), String> {
    let body = serde_json::to_vec(msg).map_err(|e| format!("serialize LSP JSON: {e}"))?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())
        .and_then(|_| writer.write_all(&body))
        .and_then(|_| writer.flush())
        .map_err(|e| format!("write LSP message: {e}"))
}

fn make_diagnostic(
    line_0: usize,
    end_line_0: usize,
    severity: u32,
    code: &str,
    source: &str,
    message: &str,
) -> Value {
    json!({
        "range": {
            "start": { "line": line_0, "character": 0 },
            "end": { "line": end_line_0.max(line_0), "character": 120 }
        },
        "severity": severity,
        "code": code,
        "source": source,
        "message": message
    })
}

fn find_key_line_0(text: &str, key: &str) -> usize {
    for (idx, raw) in text.lines().enumerate() {
        let trimmed = raw.trim_start();
        if let Some(rest) = trimmed.strip_prefix(key) {
            if rest.trim_start().starts_with('=') {
                return idx;
            }
        }
    }
    0
}

fn compute_spec_diagnostics(root: &Path, path: &Path, text: &str) -> Vec<Value> {
    let mut diags = Vec::new();
    let doc: SpecTomlDoc = match toml::from_str(text) {
        Ok(d) => d,
        Err(e) => {
            let line = e
                .span()
                .map(|sp| text[..sp.start.min(text.len())].matches('\n').count())
                .unwrap_or(0);
            diags.push(make_diagnostic(
                line,
                line,
                1,
                "spec/malformed-toml",
                "cellproof-spec",
                &format!("Malformed .spec.toml: {e}"),
            ));
            return diags;
        }
    };

    let fns = match doc.resolved_functions(None) {
        Ok(f) => f,
        Err(e) => {
            diags.push(make_diagnostic(
                0,
                0,
                1,
                "spec/missing-function",
                "cellproof-spec",
                &e,
            ));
            return diags;
        }
    };

    let req_line = find_key_line_0(text, "requires");
    let ens_line = find_key_line_0(text, "ensures");
    let fast_limits = RunnerLimits {
        timeout_ms: 800,
        ..RunnerLimits::default()
    };

    for f in &fns {
        let mut pred_ok = true;
        if let Err(e) = parse_predicate(&f.requires) {
            pred_ok = false;
            diags.push(make_diagnostic(
                req_line,
                req_line,
                1,
                "spec/invalid-predicate",
                "cellproof-spec",
                &format!("Function `{}` invalid requires predicate: {e}", f.function),
            ));
        }
        if let Err(e) = parse_predicate(&f.ensures) {
            pred_ok = false;
            diags.push(make_diagnostic(
                ens_line,
                ens_line,
                1,
                "spec/invalid-predicate",
                "cellproof-spec",
                &format!("Function `{}` invalid ensures predicate: {e}", f.function),
            ));
        }
        if !pred_ok {
            continue;
        }

        let contract = ContractSpec {
            function: f.function.clone(),
            params: f.params.clone(),
            requires_expr: f.requires.clone(),
            ensures_expr: f.ensures.clone(),
        };

        let vac = match check_contract_non_vacuous(&contract) {
            Ok(v) if v.satisfiable => Some(v),
            _ => check_contract_non_vacuous_qfbv(&contract, &fast_limits),
        };
        match vac {
            Some(v) if !v.satisfiable => {
                diags.push(make_diagnostic(
                    req_line,
                    req_line,
                    1,
                    "spec/vacuous-requires",
                    "cellproof-spec",
                    &format!(
                        "Vacuous precondition for `{}`: no inputs satisfy `requires` ({})",
                        f.function, v.reason
                    ),
                ));
            }
            Some(v) => {
                if let Some(w) = v.weak_spec_warning {
                    diags.push(make_diagnostic(
                        ens_line,
                        ens_line,
                        2,
                        "spec/weak-ensures",
                        "cellproof-spec",
                        &format!("WeakSpec warning for `{}`: {w}", f.function),
                    ));
                } else if let Some(
                    WeakSpecVerdict::WeakSpecWarning { detail, .. }
                    | WeakSpecVerdict::WeakSpecRefused { detail, .. },
                ) = check_weak_spec_qfbv(&contract, &f.return_type, false, &fast_limits)
                {
                    diags.push(make_diagnostic(
                        ens_line,
                        ens_line,
                        2,
                        "spec/weak-ensures",
                        "cellproof-spec",
                        &format!("WeakSpec warning for `{}`: {detail}", f.function),
                    ));
                }
            }
            None => {}
        }
    }

    // Check spec.lock pin status if `.agents/specs/spec.lock` exists.
    let lock_path = root.join(".agents/specs/spec.lock");
    if lock_path.is_file() {
        if let Ok(lock_text) = std::fs::read_to_string(&lock_path) {
            if let Ok(parsed_lock) = SignedSpecLock::parse(&lock_text) {
                let rel = path
                    .strip_prefix(root)
                    .unwrap_or(path)
                    .to_string_lossy()
                    .replace('\\', "/");
                let live_sha = sha256_hex(text.as_bytes());
                let matched = parsed_lock.entries.iter().find(|(p, _)| {
                    let norm = p.replace('\\', "/");
                    norm == rel || norm.ends_with(&format!("/{rel}"))
                });
                match matched {
                    None => diags.push(make_diagnostic(
                        0,
                        0,
                        2,
                        "spec-guard/unpinned-spec",
                        "cellproof-spec-guard",
                        &format!(
                            "Spec `{rel}` is not pinned in .agents/specs/spec.lock (human must run `cellproof lock-spec --sign`)"
                        ),
                    )),
                    Some((_, locked_sha)) if locked_sha != &live_sha => diags.push(make_diagnostic(
                        0,
                        0,
                        2,
                        "spec-guard/modified-locked-spec",
                        "cellproof-spec-guard",
                        &format!(
                            "Spec `{rel}` differs from locked SHA-256 in .agents/specs/spec.lock (re-sign required)"
                        ),
                    )),
                    Some(_) => {}
                }
            }
        }
    }

    diags
}

/// Compute LSP `Diagnostic[]` JSON array for a source file or `.spec.toml` document.
pub fn compute_lsp_diagnostics(root: &Path, uri: &str, text: &str) -> Vec<Value> {
    let path = uri_to_path(uri).unwrap_or_else(|| PathBuf::from(uri));
    let fname = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or_default();
    if fname.ends_with(".spec.toml") {
        return compute_spec_diagnostics(root, &path, text);
    }

    let Some(lang) = infer_language(&path) else {
        return Vec::new();
    };
    let label = path.to_string_lossy().replace('\\', "/");
    let mut diags = Vec::new();

    if let Ok(ac) = scan_source(text, lang, &label, ScanOptions::default()) {
        for v in ac.violations {
            let line0 = v.line.saturating_sub(1);
            diags.push(make_diagnostic(
                line0,
                line0,
                1,
                &v.rule_id,
                "cellproof-anticheat",
                &format!("[{}] {}", v.rule_id, v.message),
            ));
        }
    }

    if let Ok(sub) = check_language_subset(text, lang, &label) {
        for f in sub.findings {
            let s0 = f.line_start.saturating_sub(1);
            let e0 = f.line_end.saturating_sub(1).max(s0);
            diags.push(make_diagnostic(
                s0,
                e0,
                2,
                &f.rule_id,
                "cellproof-subset",
                &format!("[{}] {}", f.rule_id, f.message),
            ));
        }
    }

    diags
}

fn extract_ident_at(text: &str, line_0: usize, col_0: usize) -> Option<String> {
    let line = text.lines().nth(line_0)?;
    let bytes = line.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let idx = col_0.min(bytes.len().saturating_sub(1));
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let pivot = if is_id(bytes[idx]) {
        idx
    } else if idx > 0 && is_id(bytes[idx - 1]) {
        idx - 1
    } else {
        return None;
    };
    let mut start = pivot;
    while start > 0 && is_id(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = pivot + 1;
    while end < bytes.len() && is_id(bytes[end]) {
        end += 1;
    }
    Some(line[start..end].to_string())
}

fn format_receipt_summary(root: &Path, target_name: &str) -> String {
    let receipt_path = root
        .join(".agents/receipts")
        .join(format!("{target_name}.proof.json"));
    if !receipt_path.is_file() {
        return String::from("Unverified (no receipt in `.agents/receipts/`)");
    }
    match load_receipt(&receipt_path) {
        Ok(rec) => {
            let fresh = verify_receipt_freshness(&rec, root, None, true).is_ok();
            let status = if fresh { "Fresh" } else { "Stale" };
            format!(
                "**{}** ({status} — {} obligations, tool `{}`)",
                rec.assurance_level,
                rec.obligations.len(),
                rec.verifier_tool
            )
        }
        Err(_) => String::from("Malformed receipt"),
    }
}

fn compute_hover(root: &Path, uri: &str, text: &str, line_0: usize, col_0: usize) -> Option<Value> {
    let path = uri_to_path(uri).unwrap_or_else(|| PathBuf::from(uri));
    let fname = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or_default();

    if fname.ends_with(".spec.toml") {
        let doc: SpecTomlDoc = toml::from_str(text).ok()?;
        let stem = fname.strip_suffix(".spec.toml").unwrap_or(fname);
        let target_name = doc.target.as_deref().unwrap_or(stem);
        let fns = doc.resolved_functions(None).ok()?;
        let receipt_str = format_receipt_summary(root, target_name);
        let mut md = format!("### CellProof Spec `{target_name}`\n- **Receipt:** {receipt_str}\n");
        for f in fns {
            md.push_str(&format!(
                "- **Function `{}`** (`-> {}`)\n  - `requires`: `{}`\n  - `ensures`: `{}`\n",
                f.function, f.return_type, f.requires, f.ensures
            ));
        }
        return Some(json!({
            "contents": { "kind": "markdown", "value": md }
        }));
    }

    let ident = extract_ident_at(text, line_0, col_0)?;
    let specs_dir = root.join(".agents/specs");
    if !specs_dir.is_dir() {
        return None;
    }
    let mut spec_files: Vec<PathBuf> = std::fs::read_dir(&specs_dir)
        .ok()?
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

    for sp in spec_files {
        let Ok(doc) = load_spec_toml(&sp) else {
            continue;
        };
        let Ok(fns) = doc.resolved_functions(None) else {
            continue;
        };
        if let Some(f) = fns.into_iter().find(|f| f.function == ident) {
            let stem = sp
                .file_name()
                .and_then(|n| n.to_str())
                .and_then(|n| n.strip_suffix(".spec.toml"))
                .unwrap_or("target");
            let target_name = doc.target.as_deref().unwrap_or(stem);
            let receipt_str = format_receipt_summary(root, target_name);
            let rel_spec = sp
                .strip_prefix(root)
                .unwrap_or(&sp)
                .to_string_lossy()
                .replace('\\', "/");
            let md = format!(
                "### CellProof Contract `{}`\n- **Spec:** `{}`\n- **Receipt:** {}\n- **Return:** `{}`\n- **requires:** `{}`\n- **ensures:** `{}`\n",
                f.function, rel_spec, receipt_str, f.return_type, f.requires, f.ensures
            );
            return Some(json!({
                "contents": { "kind": "markdown", "value": md }
            }));
        }
    }
    None
}

/// Run an LSP 3.17 stdio session over arbitrary `BufRead`/`Write` streams.
/// Returns process exit code (`0` on clean `shutdown` + `exit`, `1` on unrequested `exit`).
pub fn run_lsp_session<R: BufRead, W: Write>(
    initial_root: &Path,
    reader: &mut R,
    writer: &mut W,
) -> Result<i32, String> {
    let mut workspace_root = initial_root.to_path_buf();
    let mut open_docs: BTreeMap<String, String> = BTreeMap::new();
    let mut shutdown_requested = false;

    while let Some(msg) = read_lsp_message(reader)? {
        let id = msg.get("id").cloned();
        let method = msg
            .get("method")
            .and_then(Value::as_str)
            .unwrap_or_default();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);

        match method {
            "initialize" => {
                if workspace_root == Path::new(".") {
                    if let Some(root_uri) = params.get("rootUri").and_then(Value::as_str) {
                        if let Some(p) = uri_to_path(root_uri) {
                            workspace_root = p;
                        }
                    } else if let Some(root_path) = params.get("rootPath").and_then(Value::as_str) {
                        workspace_root = PathBuf::from(root_path);
                    }
                }
                if let Some(req_id) = id {
                    let resp = json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "result": {
                            "capabilities": {
                                "textDocumentSync": {
                                    "openClose": true,
                                    "change": 1,
                                    "save": { "includeText": true }
                                },
                                "hoverProvider": true
                            },
                            "serverInfo": {
                                "name": "cellproof-lsp",
                                "version": env!("CARGO_PKG_VERSION")
                            }
                        }
                    });
                    write_lsp_message(writer, &resp)?;
                }
            }
            "initialized" => {}
            "textDocument/didOpen" => {
                if let Some(td) = params.get("textDocument") {
                    if let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(Value::as_str),
                        td.get("text").and_then(Value::as_str),
                    ) {
                        open_docs.insert(uri.to_string(), text.to_string());
                        let diags = compute_lsp_diagnostics(&workspace_root, uri, text);
                        let notif = json!({
                            "jsonrpc": "2.0",
                            "method": "textDocument/publishDiagnostics",
                            "params": { "uri": uri, "diagnostics": diags }
                        });
                        write_lsp_message(writer, &notif)?;
                    }
                }
            }
            "textDocument/didChange" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|t| t.get("uri"))
                    .and_then(Value::as_str)
                {
                    if let Some(text) = params
                        .get("contentChanges")
                        .and_then(Value::as_array)
                        .and_then(|arr| arr.last())
                        .and_then(|c| c.get("text"))
                        .and_then(Value::as_str)
                    {
                        open_docs.insert(uri.to_string(), text.to_string());
                        let diags = compute_lsp_diagnostics(&workspace_root, uri, text);
                        let notif = json!({
                            "jsonrpc": "2.0",
                            "method": "textDocument/publishDiagnostics",
                            "params": { "uri": uri, "diagnostics": diags }
                        });
                        write_lsp_message(writer, &notif)?;
                    }
                }
            }
            "textDocument/didSave" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|t| t.get("uri"))
                    .and_then(Value::as_str)
                {
                    let text_opt = params
                        .get("text")
                        .and_then(Value::as_str)
                        .map(String::from)
                        .or_else(|| uri_to_path(uri).and_then(|p| std::fs::read_to_string(p).ok()))
                        .or_else(|| open_docs.get(uri).cloned());
                    if let Some(text) = text_opt {
                        open_docs.insert(uri.to_string(), text.clone());
                        let diags = compute_lsp_diagnostics(&workspace_root, uri, &text);
                        let notif = json!({
                            "jsonrpc": "2.0",
                            "method": "textDocument/publishDiagnostics",
                            "params": { "uri": uri, "diagnostics": diags }
                        });
                        write_lsp_message(writer, &notif)?;
                    }
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|t| t.get("uri"))
                    .and_then(Value::as_str)
                {
                    open_docs.remove(uri);
                    let notif = json!({
                        "jsonrpc": "2.0",
                        "method": "textDocument/publishDiagnostics",
                        "params": { "uri": uri, "diagnostics": [] }
                    });
                    write_lsp_message(writer, &notif)?;
                }
            }
            "textDocument/hover" => {
                if let Some(req_id) = id {
                    let hover_res = (|| -> Option<Value> {
                        let uri = params
                            .get("textDocument")
                            .and_then(|t| t.get("uri"))
                            .and_then(Value::as_str)?;
                        let pos = params.get("position")?;
                        let line = pos.get("line").and_then(Value::as_u64)? as usize;
                        let ch = pos.get("character").and_then(Value::as_u64)? as usize;
                        let text = open_docs.get(uri).cloned().or_else(|| {
                            uri_to_path(uri).and_then(|p| std::fs::read_to_string(p).ok())
                        })?;
                        compute_hover(&workspace_root, uri, &text, line, ch)
                    })()
                    .unwrap_or(Value::Null);
                    let resp = json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "result": hover_res
                    });
                    write_lsp_message(writer, &resp)?;
                }
            }
            "shutdown" => {
                shutdown_requested = true;
                if let Some(req_id) = id {
                    let resp = json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "result": Value::Null
                    });
                    write_lsp_message(writer, &resp)?;
                }
            }
            "exit" => {
                return Ok(if shutdown_requested { 0 } else { 1 });
            }
            _ => {
                if let Some(req_id) = id {
                    let resp = json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "error": {
                            "code": -32601,
                            "message": format!("Method not found: {method}")
                        }
                    });
                    write_lsp_message(writer, &resp)?;
                }
            }
        }
    }

    Ok(0)
}

pub fn run_lsp(root: PathBuf) -> ExitCode {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = io::BufReader::new(stdin.lock());
    let mut writer = stdout.lock();
    match run_lsp_session(&root, &mut reader, &mut writer) {
        Ok(code) => ExitCode::from(code as u8),
        Err(e) => {
            eprintln!("cellproof lsp: {e}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    fn frame(v: &Value) -> Vec<u8> {
        let mut out = Vec::new();
        write_lsp_message(&mut out, v).unwrap();
        out
    }

    #[test]
    fn lsp_session_emits_anticheat_spec_diagnostics_and_hover_cards() {
        let tmp = tempfile::tempdir().unwrap();
        let specs_dir = tmp.path().join(".agents/specs");
        let src_dir = tmp.path().join("src");
        std::fs::create_dir_all(&specs_dir).unwrap();
        std::fs::create_dir_all(&src_dir).unwrap();

        let spec_path = specs_dir.join("math.spec.toml");
        let spec_body = "target = \"math\"\nlanguage = \"rust\"\nentry = \"src/math.rs\"\nfunction = \"add_one\"\nreturn_type = \"u64\"\nrequires = \"x <= 100\"\nensures = \"result == x + 1\"\n\n[params]\nx = \"u64\"\n";
        std::fs::write(&spec_path, spec_body).unwrap();

        let src_path = src_dir.join("math.rs");
        let src_bad = "pub fn add_one(x: u64) -> u64 {\n    unsafe { x + 1 }\n}\n";
        std::fs::write(&src_path, src_bad).unwrap();

        let root_uri = format!("file://{}", tmp.path().to_string_lossy().replace('\\', "/"));
        let src_uri = format!("file://{}", src_path.to_string_lossy().replace('\\', "/"));
        let bad_spec_uri = format!(
            "file://{}/vacuous.spec.toml",
            specs_dir.to_string_lossy().replace('\\', "/")
        );
        let vacuous_spec = "target = \"vac\"\nlanguage = \"rust\"\nfunction = \"f\"\nreturn_type = \"u64\"\nrequires = \"x > 10 && x < 5\"\nensures = \"result == x\"\n\n[params]\nx = \"u64\"\n";

        let mut input = Vec::new();
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "rootUri": root_uri }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "method": "initialized",
            "params": {}
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": src_uri,
                    "languageId": "rust",
                    "version": 1,
                    "text": src_bad
                }
            }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": src_uri },
                "position": { "line": 0, "character": 8 }
            }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": bad_spec_uri,
                    "languageId": "toml",
                    "version": 1,
                    "text": vacuous_spec
                }
            }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didClose",
            "params": { "textDocument": { "uri": src_uri } }
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "shutdown"
        })));
        input.extend(frame(&json!({
            "jsonrpc": "2.0",
            "method": "exit"
        })));

        let mut reader = Cursor::new(input);
        let mut output = Vec::new();
        let code = run_lsp_session(Path::new("."), &mut reader, &mut output).unwrap();
        assert_eq!(code, 0);

        let mut out_reader = Cursor::new(output);
        let mut msgs = Vec::new();
        while let Some(m) = read_lsp_message(&mut out_reader).unwrap() {
            msgs.push(m);
        }

        // 1. initialize response
        assert_eq!(msgs[0]["id"], json!(1));
        assert_eq!(
            msgs[0]["result"]["capabilities"]["hoverProvider"],
            json!(true)
        );

        // 2. publishDiagnostics for `math.rs` flags `unsafe` on line 1 (0-indexed)
        assert_eq!(msgs[1]["method"], json!("textDocument/publishDiagnostics"));
        let src_diags = msgs[1]["params"]["diagnostics"].as_array().unwrap();
        assert!(
            src_diags
                .iter()
                .any(|d| d["source"] == "cellproof-anticheat" && d["range"]["start"]["line"] == 1),
            "expected anticheat diagnostic on line 1, got: {src_diags:?}"
        );

        // 3. hover on `add_one` returns contract Markdown
        assert_eq!(msgs[2]["id"], json!(2));
        let hover_md = msgs[2]["result"]["contents"]["value"].as_str().unwrap();
        assert!(
            hover_md.contains("add_one") && hover_md.contains("result == x + 1"),
            "{hover_md}"
        );

        // 4. publishDiagnostics for vacuous spec flags `spec/vacuous-requires`
        assert_eq!(msgs[3]["method"], json!("textDocument/publishDiagnostics"));
        let spec_diags = msgs[3]["params"]["diagnostics"].as_array().unwrap();
        assert!(
            spec_diags
                .iter()
                .any(|d| d["code"] == "spec/vacuous-requires"),
            "expected vacuous spec diagnostic, got: {spec_diags:?}"
        );

        // 5. didClose clears diagnostics
        assert_eq!(msgs[4]["method"], json!("textDocument/publishDiagnostics"));
        assert!(msgs[4]["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty());

        // 6. shutdown response
        assert_eq!(msgs[5]["id"], json!(3));
        assert!(msgs[5]["result"].is_null());
    }
}
