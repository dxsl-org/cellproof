// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Rust `CPW1` formal verification worker daemon (drop-in replacement for `tools/cellproof-daemon/server.py`).
//!
//! Supports both raw `CPW1` frames (`magic == b"CPW1"`) and `<u32 LE><frame>` length-prefixed
//! TCP framing, signed `PayloadTooLarge` replies on frames `> MAX_SOURCE_BUNDLE_BYTES`,
//! `CancelVerifyJob`, `RT-03` `bundle_guard`, HMAC-SHA256 `worker_sig_tag`, and atomic
//! `--watch-dir` (`*.req.cpw1 -> *.rep.cpw1`) for offline QEMU lanes.

use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use cellproof_core::binary::{extract_binary_proof_note, TargetTriple};
use cellproof_core::receipt::{hex_decode_exact, sha256_hex};
use cellproof_core::vacuity_ast::ContractSpec;
use cellproof_core::wire::{
    AssuranceLevelWire, BuildJobReply, BuildJobRequest, CancelVerifyJob, FrameKind,
    ObligationKindWire, ObligationStatusRecord, ObligationStatusWire, VerifyJobReply,
    VerifyJobRequest, VerifyLanguage, VerifyVerdict, MAGIC, MAX_SOURCE_BUNDLE_BYTES,
    PROOF_NOTE_LEN,
};
use cellproof_engine::adapters::{
    AdapterRegistry, AdapterStatus, CalleeContractSummary, VerifyRequestContext,
};
use cellproof_engine::bundle_guard::{audit_bundle_entries, validate_safe_rel_path};
use cellproof_engine::compiler::{
    build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest, CompilerBackend,
    FunctionVerifyTarget,
};
use cellproof_engine::runner::local::LocalSandboxedRunner;
use cellproof_engine::runner::{CancelToken, CommandRunner, RunnerLimits};

use crate::cmd_verify::load_spec_toml;

const DEFAULT_WORKER_KEY: &[u8] = b"cellproof-dev-worker-key-v1";
const MAX_FRAME_WIRE_BYTES: usize = MAX_SOURCE_BUNDLE_BYTES + 65_536;
const MAX_CONCURRENT_TCP_CLIENTS: usize = 8;

/// Thread-safe registry mapping active `CPW1` `job_id`s to cooperative `CancelToken`s
/// so concurrent `CancelVerifyJob` frames immediately kill running subprocesses.
#[derive(Default)]
pub struct ActiveJobRegistry {
    jobs: Mutex<BTreeMap<u64, CancelToken>>,
}

impl ActiveJobRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn register(&self, job_id: u64) -> CancelToken {
        let token = CancelToken::new();
        self.jobs.lock().unwrap().insert(job_id, token.clone());
        token
    }

    pub fn cancel(&self, job_id: u64) -> bool {
        if let Some(tok) = self.jobs.lock().unwrap().get(&job_id) {
            tok.cancel();
            true
        } else {
            false
        }
    }

    pub fn remove(&self, job_id: u64) {
        self.jobs.lock().unwrap().remove(&job_id);
    }
}

struct JobGuard<'a> {
    registry: &'a ActiveJobRegistry,
    job_id: u64,
}

impl Drop for JobGuard<'_> {
    fn drop(&mut self) {
        self.registry.remove(self.job_id);
    }
}

struct SlotGuard {
    state: Arc<(Mutex<usize>, Condvar)>,
}

impl Drop for SlotGuard {
    fn drop(&mut self) {
        let (lock, cvar) = &*self.state;
        let mut active = lock.lock().unwrap();
        *active = active.saturating_sub(1);
        cvar.notify_one();
    }
}

pub struct DaemonOpts {
    pub host: String,
    pub port: u16,
    pub transport: Option<String>,
    pub watch_dir: Option<PathBuf>,
    pub worker_key: Option<String>,
    pub dev_insecure_key: bool,
    pub once: bool,
}

fn signed_error_reply(
    worker_key: &[u8],
    job_id: u64,
    verdict: VerifyVerdict,
    summary: impl Into<String>,
    elapsed_ms: u32,
) -> VerifyJobReply {
    let summary_s = summary.into();
    let mut rep = VerifyJobReply {
        job_id,
        verdict,
        assurance: AssuranceLevelWire::V0,
        proved_count: 0,
        total_count: 0,
        residual_count: 0,
        elapsed_ms,
        proof_note: [0u8; PROOF_NOTE_LEN],
        worker_sig_tag: [0u8; 32],
        summary: summary_s,
        counterexample: String::new(),
        obligations: Vec::new(),
    };
    rep.sign_worker_hmac(worker_key);
    rep
}

fn signed_build_error_reply(
    worker_key: &[u8],
    job_id: u64,
    verdict: VerifyVerdict,
    summary: impl Into<String>,
    elapsed_ms: u32,
) -> BuildJobReply {
    let summary_s: String = summary.into().chars().take(480).collect();
    let mut rep = BuildJobReply {
        job_id,
        verdict,
        assurance: AssuranceLevelWire::V0,
        proved_count: 0,
        total_count: 0,
        elapsed_ms,
        artifact_name: String::new(),
        artifact_sha256: [0u8; 32],
        proof_note: [0u8; PROOF_NOTE_LEN],
        worker_sig_tag: [0u8; 32],
        summary: summary_s,
        artifact_bytes: Vec::new(),
    };
    rep.sign_worker_hmac(worker_key);
    rep
}

fn handle_cpw1_build_frame(
    frame: &[u8],
    runner: &dyn CommandRunner,
    worker_key: &[u8],
    registry: &ActiveJobRegistry,
    start: Instant,
) -> Vec<u8> {
    let req = match BuildJobRequest::decode(frame) {
        Ok(r) => r,
        Err(err) => {
            return signed_build_error_reply(
                worker_key,
                0,
                VerifyVerdict::Failed,
                format!("malformed CPW1 build request: {err:?}"),
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
    };
    let target = match TargetTriple::parse(&req.target_triple) {
        Ok(t) => t,
        Err(e) => {
            return signed_build_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::Failed,
                e,
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
    };
    if req.source_bundle_sha256 != [0u8; 32] {
        let live_bundle_hex = sha256_hex(&req.bundle);
        let pinned_bundle_hex = cellproof_core::receipt::hex_encode(&req.source_bundle_sha256);
        if live_bundle_hex != pinned_bundle_hex {
            return signed_build_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                "source bundle digest mismatch against CPW1 pinned source_bundle_sha256",
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
    }
    let bundle_val: serde_json::Value = match serde_json::from_slice(&req.bundle) {
        Ok(v) => v,
        Err(e) => {
            return signed_build_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::Failed,
                format!("invalid JSON build bundle: {e}"),
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
    };
    let Some(files_obj) = bundle_val.get("files").and_then(|f| f.as_object()) else {
        return signed_build_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::Failed,
            "build bundle missing 'files' map",
            start.elapsed().as_millis() as u32,
        )
        .encode()
        .unwrap_or_default();
    };

    let mut bundle_entries: Vec<(String, Vec<u8>)> = Vec::with_capacity(files_obj.len());
    for (rel, content_v) in files_obj {
        let content_str = content_v.as_str().unwrap_or("");
        bundle_entries.push((rel.clone(), content_str.as_bytes().to_vec()));
    }
    if let Err(vios) = audit_bundle_entries(&bundle_entries) {
        let summary = vios
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; ");
        return signed_build_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::SecurityRefused,
            summary,
            start.elapsed().as_millis() as u32,
        )
        .encode()
        .unwrap_or_default();
    }

    let Ok(tmp) = tempfile::tempdir() else {
        return signed_build_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::Failed,
            "tempdir creation failed",
            start.elapsed().as_millis() as u32,
        )
        .encode()
        .unwrap_or_default();
    };
    for (rel, bytes) in &bundle_entries {
        let dest = tmp.path().join(rel);
        if let Some(p) = dest.parent() {
            let _ = std::fs::create_dir_all(p);
        }
        if let Err(e) = std::fs::write(&dest, bytes) {
            return signed_build_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::Failed,
                format!("write bundle file failed: {e}"),
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
    }

    let mut contract_opt = None;
    let mut param_order = Vec::new();
    let mut return_type = String::from("u64");
    let mut spec_path_opt = None;
    let mut extra_contracts: Vec<FunctionVerifyTarget> = Vec::new();
    if let Some(spec_rel) = bundle_val
        .get("spec_file")
        .and_then(|v| v.as_str())
        .filter(|s| !s.is_empty())
    {
        if let Err(v) = validate_safe_rel_path(spec_rel) {
            return signed_build_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                v.to_string(),
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
        let sp = tmp.path().join(spec_rel);
        let spec_bytes = match std::fs::read(&sp) {
            Ok(b) => b,
            Err(e) => {
                return signed_build_error_reply(
                    worker_key,
                    req.job_id,
                    VerifyVerdict::Failed,
                    format!("missing spec_file '{spec_rel}' in bundle: {e}"),
                    start.elapsed().as_millis() as u32,
                )
                .encode()
                .unwrap_or_default();
            }
        };
        let live_hex = sha256_hex(&spec_bytes);
        let pinned_hex = cellproof_core::receipt::hex_encode(&req.spec_sha256);
        if req.spec_sha256 != [0u8; 32] && live_hex != pinned_hex {
            return signed_build_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                "spec_file digest mismatch against CPW1 pinned spec_sha256",
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
        let fn_filter =
            (!req.function.is_empty() && req.function != "*").then_some(req.function.as_str());
        let mut fns = match load_spec_toml(&sp).and_then(|d| d.resolved_functions(fn_filter)) {
            Ok(f) => f,
            Err(e) => {
                return signed_build_error_reply(
                    worker_key,
                    req.job_id,
                    VerifyVerdict::Failed,
                    format!("spec_file '{spec_rel}' load/resolve failed: {e}"),
                    start.elapsed().as_millis() as u32,
                )
                .encode()
                .unwrap_or_default();
            }
        };
        if !fns.is_empty() {
            let first = fns.remove(0);
            param_order = first.param_order;
            return_type = first.return_type;
            contract_opt = Some(ContractSpec {
                function: first.function,
                params: first.params,
                requires_expr: first.requires,
                ensures_expr: first.ensures,
            });
            extra_contracts = fns
                .into_iter()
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
            spec_path_opt = Some(sp);
        }
    }

    let entry_rel = bundle_val
        .get("entry_file")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    if entry_rel != "." {
        if let Err(v) = validate_safe_rel_path(entry_rel) {
            return signed_build_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                v.to_string(),
                start.elapsed().as_millis() as u32,
            )
            .encode()
            .unwrap_or_default();
        }
    }
    let strict_spec = bundle_val
        .get("strict_spec")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let lang_str = req.language.as_str();
    let out_dir = tmp.path().join("dist");
    let cancel_token = registry.register(req.job_id);
    let _job_guard = JobGuard {
        registry,
        job_id: req.job_id,
    };
    let (report, _receipt) = build_and_verify(
        runner,
        &BuildAndVerifyOpts {
            build: BuildRequest {
                language: String::from(lang_str),
                entry_path: tmp.path().join(entry_rel),
                targets: vec![target],
                kind: if req.shared_lib {
                    ArtifactKind::SharedLib
                } else {
                    ArtifactKind::Auto
                },
                mode: if req.zero_llvm {
                    BuildMode::FastNative
                } else {
                    BuildMode::MaxOpt
                },
                backend: CompilerBackend::Auto,
                strict_zero_llvm: req.zero_llvm,
                release: req.release_opt,
                out_dir,
                limits: RunnerLimits {
                    timeout_ms: req.timeout_ms,
                    cancel_token: Some(cancel_token.clone()),
                    ..RunnerLimits::default()
                },
            },
            contract: contract_opt,
            param_order,
            return_type,
            extra_contracts,
            spec_path: spec_path_opt,
            strict_spec,
            verify_source: req.verify_source,
            source_optional: true,
            verify_binary: req.verify_binary,
            embed_cprf: true,
            project_root: tmp.path().to_path_buf(),
        },
    );

    let elapsed_ms = start.elapsed().as_millis() as u32;
    if cancel_token.is_cancelled() {
        return signed_build_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::Cancelled,
            "build job cancelled",
            elapsed_ms,
        )
        .encode()
        .unwrap_or_default();
    }
    if !report.ok || report.artifacts.is_empty() {
        let err_msg = report.errors.join("; ");
        let verdict = if err_msg.contains("ToolchainUnavailable") {
            VerifyVerdict::ToolUnavailable
        } else if err_msg.contains("Counterexample") {
            VerifyVerdict::Counterexample
        } else {
            VerifyVerdict::Failed
        };
        return signed_build_error_reply(worker_key, req.job_id, verdict, err_msg, elapsed_ms)
            .encode()
            .unwrap_or_default();
    }

    let art = &report.artifacts[0];
    let art_bytes = std::fs::read(&art.artifact_path).unwrap_or_default();
    let art_name = Path::new(&art.artifact_path)
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("artifact")
        .to_string();
    let art_sha = hex_decode_exact::<32>(&art.artifact_sha256).unwrap_or([0u8; 32]);
    let note = extract_binary_proof_note(&art_bytes).unwrap_or([0u8; PROOF_NOTE_LEN]);
    let assurance = match art.binary_assurance.as_str() {
        "V1" => AssuranceLevelWire::V1,
        "V2" => AssuranceLevelWire::V2,
        "V3" => AssuranceLevelWire::V3,
        "V4" => AssuranceLevelWire::V4,
        _ => AssuranceLevelWire::V1,
    };
    let proved = report
        .obligations
        .iter()
        .filter(|o| o.status == "Proved")
        .count() as u16;
    let total = report.obligations.len() as u16;
    let summary = format!(
        "built {} via {} ({} {}, cprf={})",
        art.target_slug,
        art.compiler_used,
        art.inspection.format,
        art.inspection.arch,
        art.cprf_embedded
    );
    let mut reply = BuildJobReply {
        job_id: req.job_id,
        verdict: VerifyVerdict::Proved,
        assurance,
        proved_count: proved,
        total_count: total,
        elapsed_ms,
        artifact_name: art_name,
        artifact_sha256: art_sha,
        proof_note: note,
        worker_sig_tag: [0u8; 32],
        summary,
        artifact_bytes: art_bytes,
    };
    reply.sign_worker_hmac(worker_key);
    reply.encode().unwrap_or_else(|_| {
        signed_build_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::PayloadTooLarge,
            "compiled artifact exceeds 16 MiB CPW1 wire ceiling",
            elapsed_ms,
        )
        .encode()
        .unwrap_or_default()
    })
}

/// Process a single raw `CPW1` request frame (`VerifyJobRequest`, `CancelVerifyJob`, or
/// `BuildJobRequest`) and return an encoded reply frame.
pub fn handle_cpw1_frame(frame: &[u8], runner: &dyn CommandRunner, worker_key: &[u8]) -> Vec<u8> {
    let registry = ActiveJobRegistry::new();
    handle_cpw1_frame_with_registry(frame, runner, worker_key, &registry)
}

/// Process a single raw `CPW1` request frame using a shared `ActiveJobRegistry` so concurrent
/// `CancelVerifyJob` frames terminate active prover/compiler subprocesses.
pub fn handle_cpw1_frame_with_registry(
    frame: &[u8],
    runner: &dyn CommandRunner,
    worker_key: &[u8],
    registry: &ActiveJobRegistry,
) -> Vec<u8> {
    let start = Instant::now();
    if frame.len() > MAX_FRAME_WIRE_BYTES {
        let rep = signed_error_reply(
            worker_key,
            0,
            VerifyVerdict::PayloadTooLarge,
            "CPW1 frame exceeds 2 MiB ceiling",
            start.elapsed().as_millis() as u32,
        );
        return rep.encode().unwrap_or_default();
    }
    if frame.len() >= 6
        && frame[0..4] == MAGIC
        && FrameKind::from_wire(frame[5]) == Some(FrameKind::SubmitBuildJob)
    {
        return handle_cpw1_build_frame(frame, runner, worker_key, registry, start);
    }
    if let Ok(cancel) = CancelVerifyJob::decode(frame) {
        let signalled = registry.cancel(cancel.job_id);
        let summary = if signalled {
            "active verification job cancelled"
        } else {
            "verification job cancelled"
        };
        let rep = signed_error_reply(
            worker_key,
            cancel.job_id,
            VerifyVerdict::Cancelled,
            summary,
            start.elapsed().as_millis() as u32,
        );
        return rep.encode().unwrap_or_default();
    }
    let req = match VerifyJobRequest::decode(frame) {
        Ok(r) => r,
        Err(err) => {
            let rep = signed_error_reply(
                worker_key,
                0,
                VerifyVerdict::Failed,
                format!("malformed CPW1 request: {err:?}"),
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
    };

    if req.source_bundle_sha256 != [0u8; 32] {
        let live_bundle_hex = sha256_hex(&req.bundle);
        let pinned_bundle_hex = cellproof_core::receipt::hex_encode(&req.source_bundle_sha256);
        if live_bundle_hex != pinned_bundle_hex {
            let rep = signed_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                "source bundle digest mismatch against CPW1 pinned source_bundle_sha256",
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
    }

    // Parse JSON source bundle: `{"entry_file": "...", "function": "...", "files": {"path": "content", ...}}`
    let bundle_val: serde_json::Value = match serde_json::from_slice(&req.bundle) {
        Ok(v) => v,
        Err(e) => {
            let rep = signed_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::Failed,
                format!("invalid JSON source bundle: {e}"),
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
    };
    let Some(files_obj) = bundle_val.get("files").and_then(|f| f.as_object()) else {
        let rep = signed_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::Failed,
            "bundle missing 'files' map",
            start.elapsed().as_millis() as u32,
        );
        return rep.encode().unwrap_or_default();
    };

    let mut bundle_entries: Vec<(String, Vec<u8>)> = Vec::with_capacity(files_obj.len());
    for (rel, content_v) in files_obj {
        let content_str = content_v.as_str().unwrap_or("");
        bundle_entries.push((rel.clone(), content_str.as_bytes().to_vec()));
    }

    // RT-03 bundle guard BEFORE writing a single byte to tempdir!
    if let Err(vios) = audit_bundle_entries(&bundle_entries) {
        let summary = vios
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("; ");
        let rep = signed_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::SecurityRefused,
            summary,
            start.elapsed().as_millis() as u32,
        );
        return rep.encode().unwrap_or_default();
    }

    // Verify pinned spec digest when `spec_file` is present in bundle
    let tmp = match tempfile::tempdir() {
        Ok(d) => d,
        Err(e) => {
            let rep = signed_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::Failed,
                format!("tempdir error: {e}"),
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
    };
    for (rel, bytes) in &bundle_entries {
        let dest = tmp.path().join(rel);
        if let Some(p) = dest.parent() {
            let _ = std::fs::create_dir_all(p);
        }
        if let Err(e) = std::fs::write(&dest, bytes) {
            let rep = signed_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::Failed,
                format!("write bundle file failed: {e}"),
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
    }

    if let Some(spec_rel) = bundle_val
        .get("spec_file")
        .and_then(|v| v.as_str())
        .filter(|s| !s.is_empty())
    {
        if let Err(v) = validate_safe_rel_path(spec_rel) {
            let rep = signed_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                v.to_string(),
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
        let spec_bytes = match std::fs::read(tmp.path().join(spec_rel)) {
            Ok(b) => b,
            Err(e) => {
                let rep = signed_error_reply(
                    worker_key,
                    req.job_id,
                    VerifyVerdict::Failed,
                    format!("missing spec_file '{spec_rel}' in bundle: {e}"),
                    start.elapsed().as_millis() as u32,
                );
                return rep.encode().unwrap_or_default();
            }
        };
        let live_hex = sha256_hex(&spec_bytes);
        let pinned_hex = cellproof_core::receipt::hex_encode(&req.spec_sha256);
        if req.spec_sha256 != [0u8; 32] && live_hex != pinned_hex {
            let rep = signed_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                "spec_file digest mismatch against CPW1 pinned spec_sha256",
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
    }

    let entry_rel = bundle_val
        .get("entry_file")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    if entry_rel != "." {
        if let Err(v) = validate_safe_rel_path(entry_rel) {
            let rep = signed_error_reply(
                worker_key,
                req.job_id,
                VerifyVerdict::SecurityRefused,
                v.to_string(),
                start.elapsed().as_millis() as u32,
            );
            return rep.encode().unwrap_or_default();
        }
    }
    let strict_spec = bundle_val
        .get("strict_spec")
        .and_then(|v| v.as_bool())
        .unwrap_or(false);
    let fn_name = if !req.function.is_empty() {
        req.function.clone()
    } else {
        bundle_val
            .get("function")
            .and_then(|v| v.as_str())
            .unwrap_or("main")
            .to_string()
    };
    let lang_str = match req.language {
        VerifyLanguage::Rust => "rust",
        VerifyLanguage::C => "c",
        VerifyLanguage::Cpp => "cpp",
        VerifyLanguage::Zig => "zig",
        VerifyLanguage::Python => "python",
        VerifyLanguage::Lean4Manual => "lean4",
    };

    let mut fn_targets: Vec<(ContractSpec, Vec<String>, String, u32)> = Vec::new();
    if let Some(spec_rel) = bundle_val
        .get("spec_file")
        .and_then(|v| v.as_str())
        .filter(|s| !s.is_empty())
    {
        let fn_filter =
            (!req.function.is_empty() && req.function != "*").then_some(req.function.as_str());
        let fns = match load_spec_toml(&tmp.path().join(spec_rel))
            .and_then(|doc| doc.resolved_functions(fn_filter))
        {
            Ok(f) => f,
            Err(e) => {
                let rep = signed_error_reply(
                    worker_key,
                    req.job_id,
                    VerifyVerdict::Failed,
                    format!("spec_file '{spec_rel}' load/resolve failed: {e}"),
                    start.elapsed().as_millis() as u32,
                );
                return rep.encode().unwrap_or_default();
            }
        };
        for f in fns {
            fn_targets.push((
                ContractSpec {
                    function: f.function,
                    params: f.params,
                    requires_expr: f.requires,
                    ensures_expr: f.ensures,
                },
                f.param_order,
                f.return_type,
                f.unwind,
            ));
        }
    }
    if fn_targets.is_empty() {
        fn_targets.push((
            ContractSpec {
                function: fn_name.clone(),
                params: BTreeMap::new(),
                requires_expr: String::from("true"),
                ensures_expr: String::from("true"),
            },
            Vec::new(),
            String::from("u64"),
            16,
        ));
    }

    let cancel_token = registry.register(req.job_id);
    let _job_guard = JobGuard {
        registry,
        job_id: req.job_id,
    };

    let all_summaries: BTreeMap<String, CalleeContractSummary> = fn_targets
        .iter()
        .map(|(contract, param_order, return_type, _)| {
            (
                contract.function.clone(),
                CalleeContractSummary {
                    contract: contract.clone(),
                    param_order: param_order.clone(),
                    return_type: return_type.clone(),
                },
            )
        })
        .collect();

    let mut agg_obs = Vec::new();
    let mut min_rank = u8::MAX;
    let mut last_res = None;
    for (contract, param_order, return_type, unwind) in fn_targets {
        let mut sibs = all_summaries.clone();
        sibs.remove(&contract.function);
        let ctx = VerifyRequestContext {
            language: String::from(lang_str),
            entry_file: tmp.path().join(entry_rel),
            function_name: contract.function.clone(),
            contract,
            param_order,
            return_type,
            strict_spec,
            unwind,
            lean_model_path: None,
            theorem_name: None,
            v4_spec_path: None,
            v4_spec_sha256: None,
            v4_proof_path: None,
            v4_auto: false,
            x86_lean_pkg_dir: None,
            binary_artifact: None,
            callee_contracts: sibs,
            limits: RunnerLimits {
                timeout_ms: req.timeout_ms,
                cancel_token: Some(cancel_token.clone()),
                ..RunnerLimits::default()
            },
        };
        let one = AdapterRegistry::verify(runner, &ctx);
        if one.status != AdapterStatus::Proved {
            last_res = Some(one);
            break;
        }
        let r = cellproof_core::receipt::assurance_code(&one.assurance_level).unwrap_or(2);
        min_rank = min_rank.min(r);
        for ob in one.obligations {
            if !agg_obs
                .iter()
                .any(|e: &cellproof_core::receipt::ObligationRecord| {
                    e.obligation_id == ob.obligation_id
                })
            {
                agg_obs.push(ob);
            }
        }
        last_res = Some(cellproof_engine::adapters::AdapterVerifyResult {
            status: AdapterStatus::Proved,
            assurance_level: String::from(
                cellproof_core::receipt::assurance_from_code(min_rank).unwrap_or("V2"),
            ),
            obligations: agg_obs.clone(),
            counterexamples: Vec::new(),
            subset_findings: Vec::new(),
            verifier_tool: one.verifier_tool,
            verifier_version: one.verifier_version,
            artifact_path: one.artifact_path,
            artifact_sha256: one.artifact_sha256,
            raw_output: one.raw_output,
            weak_spec_warning: one.weak_spec_warning,
        });
    }
    let result = last_res.unwrap_or_else(|| {
        cellproof_engine::adapters::AdapterVerifyResult::blocked(
            AdapterStatus::Failed,
            "daemon",
            "no verification target resolved",
        )
    });
    let elapsed_ms = start.elapsed().as_millis() as u32;
    if cancel_token.is_cancelled() {
        let rep = signed_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::Cancelled,
            "verification job cancelled",
            elapsed_ms,
        );
        return rep.encode().unwrap_or_default();
    }
    let verdict = match result.status {
        AdapterStatus::Proved => VerifyVerdict::Proved,
        AdapterStatus::PartialVerified => VerifyVerdict::PartialVerified,
        AdapterStatus::Counterexample => VerifyVerdict::Counterexample,
        AdapterStatus::Timeout => VerifyVerdict::Timeout,
        AdapterStatus::ToolUnavailable => VerifyVerdict::ToolUnavailable,
        AdapterStatus::AntiCheatBlocked => VerifyVerdict::AntiCheatBlocked,
        AdapterStatus::SubsetRefused => VerifyVerdict::SubsetRefused,
        AdapterStatus::VacuousSpec | AdapterStatus::WeakSpecRefused => VerifyVerdict::VacuousSpec,
        AdapterStatus::SecurityRefused => VerifyVerdict::SecurityRefused,
        AdapterStatus::Failed => VerifyVerdict::Failed,
    };
    let assurance = match result.assurance_level.as_str() {
        "PartialVerified" => AssuranceLevelWire::PartialVerified,
        "V1" => AssuranceLevelWire::V1,
        "V2" => AssuranceLevelWire::V2,
        "V3" => AssuranceLevelWire::V3,
        "V4" => AssuranceLevelWire::V4,
        _ => AssuranceLevelWire::V0,
    };
    let proved_count = result
        .obligations
        .iter()
        .filter(|o| o.status == "Proved")
        .count() as u16;
    let total_count = result.obligations.len() as u16;
    let residual_count = result
        .obligations
        .iter()
        .filter(|o| o.status == "Residual")
        .count() as u16;
    let wire_obs: Vec<ObligationStatusRecord> = result
        .obligations
        .iter()
        .map(|o| ObligationStatusRecord {
            kind: match o.kind.as_str() {
                "safety" => ObligationKindWire::Safety,
                "contract" => ObligationKindWire::Contract,
                "vacuity_sat" => ObligationKindWire::VacuitySat,
                "theorem" => ObligationKindWire::Theorem,
                _ => ObligationKindWire::BinaryEquiv,
            },
            status: match o.status.as_str() {
                "Proved" => ObligationStatusWire::Proved,
                "Residual" => ObligationStatusWire::Residual,
                "Counterexample" => ObligationStatusWire::Counterexample,
                "Timeout" => ObligationStatusWire::Timeout,
                _ => ObligationStatusWire::Failed,
            },
            elapsed_ms: o.elapsed_ms as u32,
            function: o.function.clone(),
            solver: o.solver.clone(),
            detail: o.detail.clone(),
        })
        .collect();
    let summary = result.raw_output.chars().take(480).collect::<String>();
    let cex = result
        .counterexamples
        .first()
        .map(|c| c.property_violated.clone())
        .unwrap_or_default();
    let mut reply = VerifyJobReply {
        job_id: req.job_id,
        verdict,
        assurance,
        proved_count,
        total_count,
        residual_count,
        elapsed_ms,
        proof_note: [0u8; PROOF_NOTE_LEN],
        worker_sig_tag: [0u8; 32],
        summary,
        counterexample: cex,
        obligations: wire_obs,
    };
    reply.sign_worker_hmac(worker_key);
    reply.encode().unwrap_or_else(|_| {
        signed_error_reply(
            worker_key,
            req.job_id,
            VerifyVerdict::Failed,
            "failed to encode CPW1 reply",
            elapsed_ms,
        )
        .encode()
        .unwrap_or_default()
    })
}

/// Process all pending `*.req.cpw1` files in `watch_dir` atomically (`*.rep.cpw1.tmp -> *.rep.cpw1`).
pub fn process_watch_dir_once(
    watch_dir: &Path,
    runner: &dyn CommandRunner,
    worker_key: &[u8],
) -> Result<usize, String> {
    std::fs::create_dir_all(watch_dir).map_err(|e| format!("watch_dir mkdir: {e}"))?;
    let mut processed = 0usize;
    let mut reqs: Vec<PathBuf> = std::fs::read_dir(watch_dir)
        .map_err(|e| format!("watch_dir read: {e}"))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|s| s.ends_with(".req.cpw1"))
        })
        .collect();
    reqs.sort();

    for req_path in reqs {
        let name = req_path.file_name().unwrap().to_string_lossy();
        let stem = name.trim_end_matches(".req.cpw1");
        let rep_path = watch_dir.join(format!("{stem}.rep.cpw1"));
        if rep_path.exists() {
            continue;
        }
        let raw = std::fs::read(&req_path).unwrap_or_default();
        let reply_bytes = handle_cpw1_frame(&raw, runner, worker_key);
        let tmp_rep = watch_dir.join(format!("{stem}.rep.cpw1.tmp"));
        std::fs::write(&tmp_rep, &reply_bytes).map_err(|e| format!("write tmp reply: {e}"))?;
        std::fs::rename(&tmp_rep, &rep_path).map_err(|e| format!("rename reply: {e}"))?;
        processed += 1;
    }
    Ok(processed)
}

fn handle_tcp_client(
    mut stream: TcpStream,
    runner: &dyn CommandRunner,
    worker_key: &[u8],
    registry: &ActiveJobRegistry,
) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(30)));
    let mut prefix = [0u8; 4];
    if stream.read_exact(&mut prefix).is_err() {
        return;
    }
    let (frame, use_length_prefix) = if prefix == MAGIC {
        // Raw CPW1 frame: read until EOF bounded by MAX_FRAME_WIRE_BYTES + 1
        let mut buf = prefix.to_vec();
        let _ = (&mut stream)
            .take((MAX_FRAME_WIRE_BYTES + 1) as u64)
            .read_to_end(&mut buf);
        (buf, false)
    } else {
        let frame_len = u32::from_le_bytes(prefix) as usize;
        if frame_len > MAX_FRAME_WIRE_BYTES {
            let rep = signed_error_reply(
                worker_key,
                0,
                VerifyVerdict::PayloadTooLarge,
                "CPW1 TCP frame exceeds 2 MiB ceiling",
                0,
            )
            .encode()
            .unwrap_or_default();
            let _ = stream.write_all(&(rep.len() as u32).to_le_bytes());
            let _ = stream.write_all(&rep);
            return;
        }
        let mut buf = vec![0u8; frame_len];
        if stream.read_exact(&mut buf).is_err() {
            return;
        }
        (buf, true)
    };

    let rep = handle_cpw1_frame_with_registry(&frame, runner, worker_key, registry);
    if use_length_prefix {
        let _ = stream.write_all(&(rep.len() as u32).to_le_bytes());
    }
    let _ = stream.write_all(&rep);
}

pub fn run_daemon(opts: DaemonOpts) -> ExitCode {
    let worker_key: Vec<u8> = match opts
        .worker_key
        .or_else(|| std::env::var("CELLPROOF_WORKER_KEY").ok())
        .filter(|k| !k.trim().is_empty())
    {
        Some(k) => k.into_bytes(),
        None if opts.dev_insecure_key => {
            eprintln!(
                "cellproof daemon: WARNING using insecure development HMAC key (--dev-insecure-key)"
            );
            DEFAULT_WORKER_KEY.to_vec()
        }
        None => {
            eprintln!(
                "cellproof daemon: refusing to start without HMAC worker key; pass --worker-key <secret>, set CELLPROOF_WORKER_KEY, or pass --dev-insecure-key for local dev"
            );
            return ExitCode::from(2);
        }
    };
    let runner = Arc::new(LocalSandboxedRunner::new());
    let worker_key = Arc::new(worker_key);
    let registry = Arc::new(ActiveJobRegistry::new());

    let effective_transport = opts
        .transport
        .as_deref()
        .unwrap_or(if opts.watch_dir.is_some() {
            "virtio-dir"
        } else {
            "tcp"
        });

    match effective_transport {
        "virtio-dir" => {
            let Some(dir) = opts.watch_dir else {
                eprintln!("cellproof daemon: --watch-dir required for --transport virtio-dir");
                return ExitCode::from(2);
            };
            loop {
                if let Err(e) = process_watch_dir_once(&dir, runner.as_ref(), &worker_key) {
                    eprintln!("cellproof daemon: {e}");
                    return ExitCode::from(1);
                }
                if opts.once {
                    return ExitCode::SUCCESS;
                }
                std::thread::sleep(Duration::from_millis(100));
            }
        }
        "tcp" | "both" => {
            if effective_transport == "both" {
                let Some(wd) = opts.watch_dir.clone() else {
                    eprintln!("cellproof daemon: --watch-dir required for --transport both");
                    return ExitCode::from(2);
                };
                if opts.once {
                    let _ = process_watch_dir_once(&wd, runner.as_ref(), &worker_key);
                } else {
                    let runner_w = Arc::clone(&runner);
                    let key_w = Arc::clone(&worker_key);
                    std::thread::spawn(move || loop {
                        let _ = process_watch_dir_once(&wd, runner_w.as_ref(), &key_w);
                        std::thread::sleep(Duration::from_millis(100));
                    });
                }
            }
            let bind_addr = format!("{}:{}", opts.host, opts.port);
            let listener = match TcpListener::bind(&bind_addr) {
                Ok(l) => l,
                Err(e) => {
                    eprintln!("cellproof daemon: bind {bind_addr} failed: {e}");
                    return ExitCode::from(1);
                }
            };
            eprintln!("cellproof daemon listening on {bind_addr}");
            let slots = Arc::new((Mutex::new(0usize), Condvar::new()));
            for stream in listener.incoming().flatten() {
                if opts.once {
                    handle_tcp_client(stream, runner.as_ref(), &worker_key, &registry);
                    break;
                }
                let (lock, cvar) = &*slots;
                let mut active = lock.lock().unwrap();
                while *active >= MAX_CONCURRENT_TCP_CLIENTS {
                    active = cvar.wait(active).unwrap();
                }
                *active += 1;
                drop(active);

                let runner_c = Arc::clone(&runner);
                let key_c = Arc::clone(&worker_key);
                let reg_c = Arc::clone(&registry);
                let slots_c = Arc::clone(&slots);
                std::thread::spawn(move || {
                    let _guard = SlotGuard { state: slots_c };
                    handle_tcp_client(stream, runner_c.as_ref(), &key_c, &reg_c);
                });
            }
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("cellproof daemon: unknown --transport '{other}'");
            ExitCode::from(2)
        }
    }
}
