// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Optional thin host-pinned stdio JSON-RPC 2.0 MCP server (`--features mcp`).
//!
//! Security boundary:
//!   - `--project-root`, `--lock`, `--pubkey`, and `--strict-spec` are pinned at startup by the
//!     host and CANNOT be overridden by the AI via JSON-RPC arguments.
//!   - Every user-supplied path argument is strictly confined inside `--project-root`
//!     (`resolve_confined_path`: refuses absolute paths, `..` traversal, and symlink escapes).
//!   - Exposes ONLY 9 host-pinned read/verify/diagnose/hunt tools (`proof_scan`, `proof_verify`,
//!     `proof_check_receipt`, `proof_explain_spec`, `proof_check`, `proof_cegis_diagnose`,
//!     `proof_infer_spec`, `proof_inspect_bin`, `proof_hunt`); NEVER exposes `lock-spec`, `keygen`,
//!     `sign-bin`, `cegis run`, `build`, `fuzz`, or `agent install`.
//!   - Rejects forbidden override arguments at runtime and caps tool output at 32 KiB.

use std::io::{self, BufRead, Write};
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;

use cellproof_engine::bug_hunt::{hunt_source_paths, HuntOptions};
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::RunnerLimits;
use cellproof_engine::spec_infer::infer_specs_for_source;
use serde_json::{json, Value};

use crate::cmd_binary::{execute_inspect_bin, InspectBinOpts};
use crate::cmd_cegis::{execute_cegis_diagnose_with_runner_in_root, CegisDiagnoseCliOpts};
use crate::cmd_check::{execute_check_with_runner, CheckCliOpts};
use crate::cmd_explain::explain_spec_with_runner;
use crate::cmd_lock::enforce_workspace_lock_policy;
use crate::cmd_receipt::check_receipt_target;
use crate::cmd_scan::scan_files;
use crate::cmd_verify::{execute_verify_with_runner_in_root, VerifyCliOpts};

const MAX_MCP_OUTPUT_BYTES: usize = 32 * 1024;
const MAX_MCP_LINE_BYTES: usize = 2 * 1024 * 1024;
const MAX_MCP_SCAN_FILES: usize = 256;
const FORBIDDEN_OVERRIDE_KEYS: &[&str] = &[
    "allow_partial",
    "pubkey",
    "lock",
    "lock_path",
    "threshold",
    "revoked",
    "strict_spec",
    "project_root",
    "root",
    "out",
    "out_dir",
    "receipt_out",
    "key",
    "ssh_key",
    "sign",
    "passphrase_env",
    "passphrase_stdin",
    "watch",
];

#[derive(Clone, Debug)]
pub struct McpPinnedConfig {
    pub project_root: PathBuf,
    pub lock: PathBuf,
    pub pubkey: PathBuf,
    pub revoked: Option<PathBuf>,
    pub threshold: Option<usize>,
    pub strict_spec: bool,
}

/// Resolve a user-supplied relative path strictly inside `project_root`.
/// Fails closed on empty paths, NUL bytes, absolute/drive paths, `..` traversal, and symlinks
/// resolving outside `project_root`.
pub fn resolve_confined_path(project_root: &Path, raw_rel: &str) -> Result<PathBuf, String> {
    let trimmed = raw_rel.trim();
    if trimmed.is_empty() || trimmed.contains('\0') {
        return Err(String::from(
            "SecurityRefused: PathEscape: empty or NUL-containing MCP path is forbidden",
        ));
    }
    let has_win_drive = trimmed.len() >= 2
        && trimmed.as_bytes()[0].is_ascii_alphabetic()
        && trimmed.as_bytes()[1] == b':';
    if trimmed.starts_with('/')
        || trimmed.starts_with('\\')
        || has_win_drive
        || Path::new(trimmed).is_absolute()
    {
        return Err(format!(
            "SecurityRefused: PathEscape: absolute path '{raw_rel}' is forbidden in MCP"
        ));
    }
    let norm = trimmed.replace('\\', "/");
    let mut clean_rel = PathBuf::new();
    for comp in Path::new(&norm).components() {
        match comp {
            Component::Normal(seg) => clean_rel.push(seg),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "SecurityRefused: PathEscape: path '{raw_rel}' escapes host-pinned project_root"
                ));
            }
        }
    }
    if clean_rel.as_os_str().is_empty() {
        return Err(format!(
            "SecurityRefused: PathEscape: path '{raw_rel}' resolves to empty relative path"
        ));
    }
    let canon_root = std::fs::canonicalize(project_root).map_err(|e| {
        format!(
            "SecurityRefused: invalid host-pinned project_root {}: {e}",
            project_root.display()
        )
    })?;
    let joined = canon_root.join(&clean_rel);

    for anc in joined.ancestors() {
        if anc.exists() {
            let canon_anc = std::fs::canonicalize(anc).map_err(|e| {
                format!("SecurityRefused: SymlinkEscape: canonicalize failed for '{raw_rel}': {e}")
            })?;
            if !canon_anc.starts_with(&canon_root) {
                return Err(format!(
                    "SecurityRefused: SymlinkEscape: path '{raw_rel}' resolves outside host-pinned project_root"
                ));
            }
            break;
        }
    }
    if joined.exists() {
        let canon_joined = std::fs::canonicalize(&joined).map_err(|e| {
            format!("SecurityRefused: SymlinkEscape: canonicalize failed for '{raw_rel}': {e}")
        })?;
        if !canon_joined.starts_with(&canon_root) {
            return Err(format!(
                "SecurityRefused: SymlinkEscape: path '{raw_rel}' resolves outside host-pinned project_root"
            ));
        }
    }
    Ok(joined)
}

fn tool_definitions() -> Value {
    json!([
        {
            "name": "proof_scan",
            "description": "Run fast (<1ms) anti-cheat and verifiable subset preflight scan on workspace files.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["files"],
                "properties": {
                    "files": { "type": "array", "items": { "type": "string" } },
                    "lang": { "type": "string" }
                }
            }
        },
        {
            "name": "proof_verify",
            "description": "Verify a target file against the host-pinned signed spec.lock and return verdict + CounterexampleRecord.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["entry", "spec"],
                "properties": {
                    "entry": { "type": "string" },
                    "spec": { "type": "string" },
                    "binary": { "type": "string" },
                    "lang": { "type": "string" },
                    "function": { "type": "string" },
                    "v4_auto": { "type": "boolean" }
                }
            }
        },
        {
            "name": "proof_check_receipt",
            "description": "Verify ProofReceipt JSON or ELF/PE/Mach-O CPRF proof note freshness and lock-binding against host-pinned signed spec.lock.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["target"],
                "properties": {
                    "target": { "type": "string" },
                    "require": { "type": "string", "enum": ["V1", "V2", "V3", "V4"] }
                }
            }
        },
        {
            "name": "proof_explain_spec",
            "description": "Generate concrete positive & boundary witnesses from a spec TOML for human review.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["spec"],
                "properties": {
                    "spec": { "type": "string" },
                    "count": { "type": "integer", "minimum": 1, "maximum": 5 }
                }
            }
        },
        {
            "name": "proof_check",
            "description": "Run incremental workspace verification (cellproof.toml or .agents/specs/*.spec.toml) after enforcing host-pinned signed spec.lock.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "properties": {
                    "manifest": { "type": "string" },
                    "require": { "type": "string", "enum": ["V1", "V2", "V3", "V4"] },
                    "force": { "type": "boolean" },
                    "jobs": { "type": "integer", "minimum": 1, "maximum": 8 }
                }
            }
        },
        {
            "name": "proof_cegis_diagnose",
            "description": "Emit a structured read-only CegisFeedbackPacket JSON with counterexamples and Spec-Guard repair directives.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["entry", "spec"],
                "properties": {
                    "entry": { "type": "string" },
                    "spec": { "type": "string" },
                    "binary": { "type": "string" },
                    "lang": { "type": "string" },
                    "function": { "type": "string" },
                    "iteration": { "type": "integer", "minimum": 1, "maximum": 32 },
                    "max_iters": { "type": "integer", "minimum": 1, "maximum": 32 }
                }
            }
        },
        {
            "name": "proof_infer_spec",
            "description": "Read-only automated specification mining producing V2-verified draft contracts and concrete witnesses for human review (never writes files).",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["entry"],
                "properties": {
                    "entry": { "type": "string" },
                    "lang": { "type": "string" },
                    "function": { "type": "string" }
                }
            }
        },
        {
            "name": "proof_inspect_bin",
            "description": "Inspect an ELF64 / PE32+ / Mach-O 64 binary (B1 hardening/symbols/CPRF, optional zero-spec machine-code hunt, or B2 QF_BV verification against a locked spec).",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["binary"],
                "properties": {
                    "binary": { "type": "string" },
                    "spec": { "type": "string" },
                    "function": { "type": "string" },
                    "target": { "type": "string" },
                    "require_hardening": { "type": "boolean" },
                    "hunt": { "type": "boolean" },
                    "unwind": { "type": "integer", "minimum": 1, "maximum": 64 }
                }
            }
        },
        {
            "name": "proof_hunt",
            "description": "Read-only Zero-Spec Symbolic Bug Hunter: proves absence of panics/overflows/OOB/UB or returns exact crashing lines and counterexamples.",
            "inputSchema": {
                "type": "object",
                "additionalProperties": false,
                "required": ["paths"],
                "properties": {
                    "paths": { "type": "array", "items": { "type": "string" } },
                    "lang": { "type": "string" },
                    "function": { "type": "string" },
                    "unwind": { "type": "integer", "minimum": 1, "maximum": 64 }
                }
            }
        }
    ])
}

fn truncate_32k(s: String) -> String {
    if s.len() <= MAX_MCP_OUTPUT_BYTES {
        return s;
    }
    let mut end = MAX_MCP_OUTPUT_BYTES;
    while !s.is_char_boundary(end) && end > 0 {
        end -= 1;
    }
    format!("{}\n...[truncated at 32 KiB]", &s[..end])
}

fn check_no_forbidden_overrides(args: &Value) -> Result<(), String> {
    if let Some(obj) = args.as_object() {
        for &key in FORBIDDEN_OVERRIDE_KEYS {
            if obj.contains_key(key) {
                return Err(format!(
                    "SecurityRefused: MCP argument '{key}' is host-pinned and cannot be overridden by AI"
                ));
            }
        }
    }
    Ok(())
}

/// Dispatch one JSON-RPC 2.0 request against a host-pinned `McpPinnedConfig`.
pub fn handle_mcp_request(cfg: &McpPinnedConfig, req: &Value) -> Option<Value> {
    let id = req.get("id").cloned();
    let method = req.get("method").and_then(Value::as_str).unwrap_or("");

    // Notifications carry no `id` and expect no reply.
    if method.starts_with("notifications/") && id.is_none() {
        return None;
    }
    let id_val = id.unwrap_or(Value::Null);

    match method {
        "initialize" => Some(json!({
            "jsonrpc": "2.0",
            "id": id_val,
            "result": {
                "protocolVersion": "2025-06-18",
                "capabilities": { "tools": {} },
                "serverInfo": { "name": "cellproof-mcp", "version": env!("CARGO_PKG_VERSION") }
            }
        })),
        "tools/list" => Some(json!({
            "jsonrpc": "2.0",
            "id": id_val,
            "result": { "tools": tool_definitions() }
        })),
        "tools/call" => {
            let params = req.get("params").unwrap_or(&Value::Null);
            let tool = params.get("name").and_then(Value::as_str).unwrap_or("");
            let args = params.get("arguments").unwrap_or(&Value::Null);
            if let Err(err) = check_no_forbidden_overrides(args) {
                return Some(json!({
                    "jsonrpc": "2.0",
                    "id": id_val,
                    "error": { "code": -32602, "message": err }
                }));
            }
            let out_res: Result<Value, String> = match tool {
                "proof_scan" => {
                    let raw_files = args
                        .get("files")
                        .and_then(Value::as_array)
                        .ok_or_else(|| String::from("missing 'files' array"));
                    raw_files.and_then(|arr| {
                        if arr.len() > MAX_MCP_SCAN_FILES {
                            return Err(format!(
                                "SecurityRefused: proof_scan files limit ({MAX_MCP_SCAN_FILES}) exceeded"
                            ));
                        }
                        let mut files = Vec::with_capacity(arr.len());
                        for item in arr {
                            let s = item
                                .as_str()
                                .ok_or_else(|| String::from("non-string entry in 'files'"))?;
                            files.push(resolve_confined_path(&cfg.project_root, s)?);
                        }
                        let lang = args.get("lang").and_then(Value::as_str);
                        scan_files(lang, &files)
                            .and_then(|r| serde_json::to_value(r).map_err(|e| e.to_string()))
                    })
                }
                "proof_verify" => {
                    let entry = args
                        .get("entry")
                        .and_then(Value::as_str)
                        .ok_or_else(|| String::from("missing 'entry'"))
                        .and_then(|e| resolve_confined_path(&cfg.project_root, e));
                    let spec = args
                        .get("spec")
                        .and_then(Value::as_str)
                        .ok_or_else(|| String::from("missing 'spec'"))
                        .and_then(|s| resolve_confined_path(&cfg.project_root, s));
                    let binary = match args.get("binary").and_then(Value::as_str) {
                        Some(b) => resolve_confined_path(&cfg.project_root, b).map(Some),
                        None => Ok(None),
                    };
                    entry.and_then(|e| {
                        spec.and_then(|s| {
                            binary.and_then(|b| {
                                enforce_workspace_lock_policy(
                                    &cfg.project_root,
                                    Some(&cfg.lock),
                                    Some(&cfg.pubkey),
                                    cfg.revoked.as_deref(),
                                    cfg.threshold,
                                    &[s.as_path()],
                                )?;
                                let runner = LocalSandboxedRunner::new();
                                execute_verify_with_runner_in_root(
                                    &runner,
                                    &VerifyCliOpts {
                                        entry: e,
                                        spec: s,
                                        binary: b,
                                        residuals: None,
                                        manual_lean: None,
                                        lock: Some(cfg.lock.clone()),
                                        pubkey: Some(cfg.pubkey.clone()),
                                        lang: args
                                            .get("lang")
                                            .and_then(Value::as_str)
                                            .map(String::from),
                                        function: args
                                            .get("function")
                                            .and_then(Value::as_str)
                                            .map(String::from),
                                        runner: String::from("local"),
                                        strict_spec: cfg.strict_spec,
                                        allow_partial: false,
                                        v4_auto: args
                                            .get("v4_auto")
                                            .and_then(Value::as_bool)
                                            .unwrap_or(false),
                                        out: None,
                                        json: true,
                                    },
                                    &cfg.project_root,
                                )
                                .and_then(|r| {
                                    serde_json::to_value(r).map_err(|err| err.to_string())
                                })
                            })
                        })
                    })
                }
                "proof_check_receipt" => args
                    .get("target")
                    .and_then(Value::as_str)
                    .ok_or_else(|| String::from("missing 'target'"))
                    .and_then(|t| resolve_confined_path(&cfg.project_root, t))
                    .and_then(|target_path| {
                        enforce_workspace_lock_policy(
                            &cfg.project_root,
                            Some(&cfg.lock),
                            Some(&cfg.pubkey),
                            cfg.revoked.as_deref(),
                            cfg.threshold,
                            &[],
                        )?;
                        check_receipt_target(
                            &target_path,
                            &cfg.project_root,
                            Some(&cfg.lock),
                            Some(&cfg.pubkey),
                            args.get("require").and_then(Value::as_str),
                            false,
                        )
                    }),
                "proof_explain_spec" => args
                    .get("spec")
                    .and_then(Value::as_str)
                    .ok_or_else(|| String::from("missing 'spec'"))
                    .and_then(|s| resolve_confined_path(&cfg.project_root, s))
                    .and_then(|spec_path| {
                        enforce_workspace_lock_policy(
                            &cfg.project_root,
                            Some(&cfg.lock),
                            Some(&cfg.pubkey),
                            cfg.revoked.as_deref(),
                            cfg.threshold,
                            &[spec_path.as_path()],
                        )?;
                        let count = args.get("count").and_then(Value::as_u64).unwrap_or(3) as usize;
                        let runner = LocalSandboxedRunner::new();
                        explain_spec_with_runner(&runner, &spec_path, count)
                            .and_then(|dto| serde_json::to_value(dto).map_err(|e| e.to_string()))
                    }),
                "proof_check" => {
                    let manifest = match args.get("manifest").and_then(Value::as_str) {
                        Some(m) => resolve_confined_path(&cfg.project_root, m).map(Some),
                        None => Ok(None),
                    };
                    manifest.and_then(|manifest_path| {
                        // Always enforce host-pinned signed spec.lock regardless of cellproof.toml contents
                        enforce_workspace_lock_policy(
                            &cfg.project_root,
                            Some(&cfg.lock),
                            Some(&cfg.pubkey),
                            cfg.revoked.as_deref(),
                            cfg.threshold,
                            &[],
                        )?;
                        let runner = LocalSandboxedRunner::new();
                        let opts = CheckCliOpts {
                            manifest: manifest_path,
                            root: cfg.project_root.clone(),
                            require: args
                                .get("require")
                                .and_then(Value::as_str)
                                .map(String::from),
                            force: args.get("force").and_then(Value::as_bool).unwrap_or(false),
                            sign: false,
                            key: None,
                            passphrase_env: None,
                            passphrase_stdin: false,
                            allow_partial: false,
                            strict_spec: cfg.strict_spec,
                            changed: false,
                            base: None,
                            cache_dir: None,
                            jobs: args.get("jobs").and_then(Value::as_u64).map(|j| j as usize),
                            format: String::from("json"),
                            watch: false,
                            poll_ms: 500,
                            max_cycles: None,
                            json: true,
                        };
                        execute_check_with_runner(&runner, &opts, None)
                            .and_then(|r| serde_json::to_value(r).map_err(|e| e.to_string()))
                    })
                }
                "proof_cegis_diagnose" => {
                    let entry = args
                        .get("entry")
                        .and_then(Value::as_str)
                        .ok_or_else(|| String::from("missing 'entry'"))
                        .and_then(|e| resolve_confined_path(&cfg.project_root, e));
                    let spec = args
                        .get("spec")
                        .and_then(Value::as_str)
                        .ok_or_else(|| String::from("missing 'spec'"))
                        .and_then(|s| resolve_confined_path(&cfg.project_root, s));
                    let binary = match args.get("binary").and_then(Value::as_str) {
                        Some(b) => resolve_confined_path(&cfg.project_root, b).map(Some),
                        None => Ok(None),
                    };
                    entry.and_then(|e| {
                        spec.and_then(|s| {
                            binary.and_then(|b| {
                                enforce_workspace_lock_policy(
                                    &cfg.project_root,
                                    Some(&cfg.lock),
                                    Some(&cfg.pubkey),
                                    cfg.revoked.as_deref(),
                                    cfg.threshold,
                                    &[s.as_path()],
                                )?;
                                let runner = LocalSandboxedRunner::new();
                                execute_cegis_diagnose_with_runner_in_root(
                                    &runner,
                                    &CegisDiagnoseCliOpts {
                                        entry: e,
                                        spec: s,
                                        binary: b,
                                        lock: Some(cfg.lock.clone()),
                                        pubkey: Some(cfg.pubkey.clone()),
                                        lang: args
                                            .get("lang")
                                            .and_then(Value::as_str)
                                            .map(String::from),
                                        function: args
                                            .get("function")
                                            .and_then(Value::as_str)
                                            .map(String::from),
                                        strict_spec: cfg.strict_spec,
                                        iteration: args
                                            .get("iteration")
                                            .and_then(Value::as_u64)
                                            .unwrap_or(1)
                                            as u32,
                                        max_iters: args
                                            .get("max_iters")
                                            .and_then(Value::as_u64)
                                            .unwrap_or(5)
                                            as u32,
                                        json: true,
                                    },
                                    &cfg.project_root,
                                )
                                .and_then(|pkt| {
                                    serde_json::to_value(pkt).map_err(|err| err.to_string())
                                })
                            })
                        })
                    })
                }
                "proof_infer_spec" => args
                    .get("entry")
                    .and_then(Value::as_str)
                    .ok_or_else(|| String::from("missing 'entry'"))
                    .and_then(|e| resolve_confined_path(&cfg.project_root, e))
                    .and_then(|entry_path| {
                        let runner = LocalSandboxedRunner::new();
                        infer_specs_for_source(
                            &runner,
                            &entry_path,
                            args.get("lang").and_then(Value::as_str),
                            args.get("function").and_then(Value::as_str),
                            &RunnerLimits::default(),
                        )
                        .and_then(|rep| serde_json::to_value(rep).map_err(|e| e.to_string()))
                    }),
                "proof_inspect_bin" => {
                    let binary = args
                        .get("binary")
                        .and_then(Value::as_str)
                        .ok_or_else(|| String::from("missing 'binary'"))
                        .and_then(|b| resolve_confined_path(&cfg.project_root, b));
                    let spec = match args.get("spec").and_then(Value::as_str) {
                        Some(s) => resolve_confined_path(&cfg.project_root, s).map(Some),
                        None => Ok(None),
                    };
                    binary.and_then(|bin_path| {
                        spec.and_then(|spec_path| {
                            let req_specs: Vec<&Path> = spec_path.as_deref().into_iter().collect();
                            enforce_workspace_lock_policy(
                                &cfg.project_root,
                                Some(&cfg.lock),
                                Some(&cfg.pubkey),
                                cfg.revoked.as_deref(),
                                cfg.threshold,
                                &req_specs,
                            )?;
                            execute_inspect_bin(&InspectBinOpts {
                                binary: bin_path,
                                function: args
                                    .get("function")
                                    .and_then(Value::as_str)
                                    .map(String::from),
                                spec: spec_path,
                                target: args
                                    .get("target")
                                    .and_then(Value::as_str)
                                    .map(String::from),
                                require_hardening: args
                                    .get("require_hardening")
                                    .and_then(Value::as_bool)
                                    .unwrap_or(false),
                                strict_spec: cfg.strict_spec,
                                hunt: args.get("hunt").and_then(Value::as_bool).unwrap_or(false),
                                unwind: args
                                    .get("unwind")
                                    .and_then(Value::as_u64)
                                    .unwrap_or(16)
                                    .clamp(1, 64) as u32,
                                runner: String::from("local"),
                                json: true,
                            })
                        })
                    })
                }
                "proof_hunt" => {
                    let raw_paths = args
                        .get("paths")
                        .and_then(Value::as_array)
                        .ok_or_else(|| String::from("missing 'paths' array"));
                    raw_paths.and_then(|arr| {
                        if arr.is_empty() {
                            return Err(String::from("proof_hunt requires at least one path"));
                        }
                        if arr.len() > MAX_MCP_SCAN_FILES {
                            return Err(format!(
                                "SecurityRefused: proof_hunt paths limit ({MAX_MCP_SCAN_FILES}) exceeded"
                            ));
                        }
                        let mut paths = Vec::with_capacity(arr.len());
                        for item in arr {
                            let s = item
                                .as_str()
                                .ok_or_else(|| String::from("non-string entry in 'paths'"))?;
                            paths.push(resolve_confined_path(&cfg.project_root, s)?);
                        }
                        let unwind = args
                            .get("unwind")
                            .and_then(Value::as_u64)
                            .unwrap_or(16)
                            .clamp(1, 64) as u32;
                        hunt_source_paths(&HuntOptions {
                            paths,
                            lang_override: args
                                .get("lang")
                                .and_then(Value::as_str)
                                .map(String::from),
                            function_filter: args
                                .get("function")
                                .and_then(Value::as_str)
                                .map(String::from),
                            unwind,
                            timeout_ms: 8_000,
                            jobs: Some(1),
                        })
                        .and_then(|rep| serde_json::to_value(rep).map_err(|e| e.to_string()))
                    })
                }
                other => Err(format!("unknown or forbidden MCP tool '{other}'")),
            };

            match out_res {
                Ok(val) => {
                    let text = truncate_32k(serde_json::to_string_pretty(&val).unwrap_or_default());
                    Some(json!({
                        "jsonrpc": "2.0",
                        "id": id_val,
                        "result": {
                            "content": [{ "type": "text", "text": text }],
                            "isError": false
                        }
                    }))
                }
                Err(err) => Some(json!({
                    "jsonrpc": "2.0",
                    "id": id_val,
                    "result": {
                        "content": [{ "type": "text", "text": truncate_32k(err) }],
                        "isError": true
                    }
                })),
            }
        }
        other => Some(json!({
            "jsonrpc": "2.0",
            "id": id_val,
            "error": { "code": -32601, "message": format!("method not found: {other}") }
        })),
    }
}

fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
) -> io::Result<Option<Result<String, ()>>> {
    let mut buf = Vec::new();
    let mut oversized = false;
    loop {
        let chunk = reader.fill_buf()?;
        if chunk.is_empty() {
            if buf.is_empty() && !oversized {
                return Ok(None);
            }
            break;
        }
        if let Some(nl) = chunk.iter().position(|&b| b == b'\n') {
            if !oversized && buf.len().saturating_add(nl) <= max_bytes {
                buf.extend_from_slice(&chunk[..nl]);
            } else {
                oversized = true;
            }
            reader.consume(nl + 1);
            break;
        }
        let len = chunk.len();
        if !oversized && buf.len().saturating_add(len) <= max_bytes {
            buf.extend_from_slice(chunk);
        } else {
            oversized = true;
        }
        reader.consume(len);
    }
    if oversized {
        return Ok(Some(Err(())));
    }
    String::from_utf8(buf)
        .map(|s| Some(Ok(s)))
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
}

pub fn run_mcp_stdio(cfg: McpPinnedConfig) -> ExitCode {
    let stdin = io::stdin();
    let mut reader = stdin.lock();
    let mut stdout = io::stdout().lock();
    while let Ok(Some(line_res)) = read_bounded_line(&mut reader, MAX_MCP_LINE_BYTES) {
        let line = match line_res {
            Ok(s) => s,
            Err(()) => {
                let err_resp = json!({
                    "jsonrpc": "2.0",
                    "id": null,
                    "error": { "code": -32600, "message": "PayloadTooLarge: JSON-RPC line exceeds 2 MiB ceiling" }
                });
                let _ = writeln!(stdout, "{err_resp}");
                let _ = stdout.flush();
                continue;
            }
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parsed: Value = match serde_json::from_str(trimmed) {
            Ok(v) => v,
            Err(e) => {
                let err_resp = json!({
                    "jsonrpc": "2.0",
                    "id": null,
                    "error": { "code": -32700, "message": format!("parse error: {e}") }
                });
                let _ = writeln!(stdout, "{err_resp}");
                let _ = stdout.flush();
                continue;
            }
        };
        if let Some(reply) = handle_mcp_request(&cfg, &parsed) {
            let _ = writeln!(stdout, "{reply}");
            let _ = stdout.flush();
        }
    }
    ExitCode::SUCCESS
}
