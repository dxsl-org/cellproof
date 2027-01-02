// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof` — Standalone 3-tier formal verification CLI, Rust `CPW1` worker daemon,
//! passphrase/SSH-signed `spec.lock`, and optional host-pinned MCP adapter (`--features mcp`).

#![forbid(unsafe_code)]

mod cmd_agent;
mod cmd_binary;
mod cmd_build;
mod cmd_cegis;
mod cmd_check;
mod cmd_doctor;
mod cmd_explain;
mod cmd_fuzz;
mod cmd_gate;
mod cmd_hunt;
mod cmd_infer;
mod cmd_lock;
mod cmd_lsp;
mod cmd_receipt;
mod cmd_sandbox;
mod cmd_scan;
mod cmd_toolchain;
mod cmd_verify;
mod daemon;
#[cfg(feature = "mcp")]
mod mcp;

use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Parser, Subcommand};

#[derive(Parser)]
#[command(
    name = "cellproof",
    version,
    about = "Formal verification CLI, CPW1 daemon, and Spec-Guard for Cellos, Haily, and AI Agents"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Initialize `.agents/specs/` and `.cellproof/` scaffolding for a language.
    Init {
        /// Target language (`rust`, `python`, `c`, `cpp`, `zig`, `typescript`).
        lang: String,
        /// Target project directory (default: current directory).
        #[arg(default_value = ".")]
        dir: PathBuf,
    },
    /// Generate an Ed25519 keypair encrypted with a human passphrase (Argon2id + AES-256-GCM).
    Keygen {
        /// Output path for the encrypted private key (keep outside the git repo!).
        #[arg(long)]
        out: Option<PathBuf>,
        /// Output path for the hex public key to commit into the repo.
        #[arg(long, default_value = ".cellproof/maintainer.pub")]
        pubkey: PathBuf,
        /// Read passphrase from this environment variable (for tests/CI).
        #[arg(long)]
        passphrase_env: Option<String>,
        /// Read passphrase from stdin line (for external password prompts/tests).
        #[arg(long)]
        passphrase_stdin: bool,
    },
    /// Lock one or more spec files into `spec.lock`, optionally signing or co-signing (`M-of-N`) with Ed25519 or SSH/FIDO2.
    LockSpec {
        /// Spec files to pin (`.spec.toml`, `.lean`, etc.). Optional when `--cosign` is passed.
        #[arg(required_unless_present = "cosign")]
        specs: Vec<PathBuf>,
        /// Output `spec.lock` path.
        #[arg(long, default_value = ".agents/specs/spec.lock")]
        out: PathBuf,
        /// Optional workspace root used to store relative spec paths inside `spec.lock`.
        #[arg(long)]
        root: Option<PathBuf>,
        /// Sign `spec.lock` cryptographically (Ed25519 encrypted key or `--ssh-key`).
        #[arg(long)]
        sign: bool,
        /// Append an additional maintainer's Ed25519 co-signature to an existing `spec.lock` (`M-of-N` quorum).
        #[arg(long)]
        cosign: bool,
        /// Path to passphrase-encrypted Ed25519 private key file.
        #[arg(long)]
        key: Option<PathBuf>,
        /// Sign via OpenSSH/FIDO2 (`ssh-keygen -Y sign -n cellproof-spec-lock`) using this key.
        #[arg(long)]
        ssh_key: Option<PathBuf>,
        /// Read key passphrase from this environment variable.
        #[arg(long)]
        passphrase_env: Option<String>,
        /// Read key passphrase from stdin.
        #[arg(long)]
        passphrase_stdin: bool,
    },
    /// Verify `spec.lock` signature(s), revocation list, M-of-N quorum, and live spec SHA-256 hashes (fail-closed).
    VerifyLock {
        /// Path to `spec.lock`.
        lock: PathBuf,
        /// Trusted Ed25519 hex public key file (`.cellproof/maintainer.pub`, supports multiple keys).
        #[arg(long)]
        pubkey: Option<PathBuf>,
        /// Trusted OpenSSH `allowed_signers` file when verifying `ssh-keygen -Y` signatures.
        #[arg(long)]
        ssh_allowed_signers: Option<PathBuf>,
        /// Optional Key Revocation List file (auto-discovers `.cellproof/revoked.pub` when omitted).
        #[arg(long)]
        revoked: Option<PathBuf>,
        /// Minimum distinct valid non-revoked maintainer signatures required (`M-of-N`, default 1).
        #[arg(long, default_value_t = 1)]
        threshold: usize,
        /// Workspace root for resolving relative spec paths.
        #[arg(long, default_value = ".")]
        root: PathBuf,
        #[arg(long)]
        json: bool,
    },
    /// Append a compromised Ed25519 maintainer public key to the Key Revocation List (`.cellproof/revoked.pub`).
    RevokeKey {
        /// 64-character hex Ed25519 public key to revoke.
        #[arg(long)]
        pubkey_hex: Option<String>,
        /// Path to a `.pub` file whose key(s) should be revoked.
        #[arg(long)]
        pubkey_file: Option<PathBuf>,
        /// Key Revocation List file to update.
        #[arg(long, default_value = ".cellproof/revoked.pub")]
        revoked_file: PathBuf,
        /// Optional human-readable revocation reason recorded as a comment.
        #[arg(long)]
        reason: Option<String>,
    },
    /// Fast `< 1 ms` Anti-Cheat + Verifiable Subset scan (zero external solver required).
    Scan {
        /// Override language (`rust`, `c`, `cpp`, `zig`, `python`, `lean4`, `typescript`).
        #[arg(long)]
        lang: Option<String>,
        #[arg(long)]
        json: bool,
        #[arg(required = true)]
        files: Vec<PathBuf>,
    },
    /// Run full formal verification pipeline (source and/or binary) and emit a `ProofReceipt` JSON.
    Verify {
        /// Source entry file or compiled binary (ELF64 / PE32+ / Mach-O 64).
        entry: PathBuf,
        /// Human-authored specification file (`.spec.toml`).
        #[arg(long)]
        spec: PathBuf,
        /// Optional compiled binary artifact to verify alongside source (Rust/Zig/C/C++ only).
        #[arg(long)]
        binary: Option<PathBuf>,
        /// Human-attested `residuals.toml` for `--allow-partial` manual Lean 4 fallback.
        #[arg(long)]
        residuals: Option<PathBuf>,
        /// Human-authored `.manual.lean` proof file for `--allow-partial` fallback.
        #[arg(long)]
        manual_lean: Option<PathBuf>,
        /// Signed `spec.lock` file to enforce.
        #[arg(long)]
        lock: Option<PathBuf>,
        /// Trusted `.cellproof/maintainer.pub` file when verifying `--lock`.
        #[arg(long)]
        pubkey: Option<PathBuf>,
        /// Override language.
        #[arg(long)]
        lang: Option<String>,
        /// Target function or symbol name.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Execution backend (`local`, `wsl`, `docker`).
        #[arg(long, default_value = "local")]
        runner: String,
        /// Refuse `WeakSpec` trivial postconditions (`ensures true` / constant-satisfiable).
        #[arg(long)]
        strict_spec: bool,
        /// Permit `PartialVerified` (`< 100%`) results with human-attested `residuals.toml`.
        #[arg(long)]
        allow_partial: bool,
        /// Auto-synthesize Lean 4 `V4` (`bv_decide` + `leanchecker`) proof directly from `.spec.toml` + binary (zero manual `.lean` files).
        #[arg(long)]
        v4_auto: bool,
        /// Write validated `ProofReceipt` JSON to this path when proved.
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },
    /// Cross-compile Rust/Zig/C/C++ apps (Windows/Linux/macOS/CellOS), verify binaries, and embed `CPRF` notes.
    Build {
        /// Entry source file (`.rs`, `.zig`, `.c`, `.cpp`).
        entry: PathBuf,
        /// Target triple(s) (`windows-x64`, `linux-x64`, `macos-arm64`, `cellos-riscv64`, or Rust/Zig triples).
        #[arg(long = "target")]
        targets: Vec<String>,
        /// Build the cross-platform matrix (`windows-x64`, `linux-x64`, `macos-arm64`).
        #[arg(long)]
        all_platforms: bool,
        /// Override source language (`rust`, `zig`, `c`, `cpp`).
        #[arg(long)]
        lang: Option<String>,
        /// Artifact kind (`auto`, `bin`, `lib`).
        #[arg(long, default_value = "auto")]
        kind: String,
        /// Build mode: `fast-native` (Zero-LLVM Tier-2), `max-opt` (LLVM / Tier-3), or `auto`.
        #[arg(long, default_value = "auto")]
        mode: String,
        /// Explicit compiler backend (`auto`, `zig-native`, `cranelift`, `tcc`, `qbe`, `zig-llvm`, `llvm`).
        #[arg(long, default_value = "auto")]
        backend: String,
        /// Fail closed if no zero-LLVM compiler/linker is available (forbids LLVM fallback).
        #[arg(long)]
        strict_zero_llvm: bool,
        /// Enable release optimizations (`-OReleaseSafe` for Zig, `-O2`/`-O3` for C/C++/Rust).
        #[arg(long)]
        release: bool,
        /// Sign each compiled binary with Ed25519 `CPRF` v2 Proof-Carrying Executable attestation.
        #[arg(long)]
        sign: bool,
        /// Path to passphrase-encrypted Ed25519 private key file (used with `--sign`).
        #[arg(long)]
        key: Option<PathBuf>,
        /// Read key passphrase from this environment variable (used with `--sign`).
        #[arg(long)]
        passphrase_env: Option<String>,
        /// Read key passphrase from stdin (used with `--sign`).
        #[arg(long)]
        passphrase_stdin: bool,
        /// Optional specification file (`.spec.toml`) for B2 binary contract verification.
        #[arg(long)]
        spec: Option<PathBuf>,
        /// Optional signed `spec.lock` to enforce before building.
        #[arg(long)]
        lock: Option<PathBuf>,
        /// Trusted `.cellproof/maintainer.pub` file when verifying `--lock`.
        #[arg(long)]
        pubkey: Option<PathBuf>,
        /// Target function symbol name to verify inside compiled binaries.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Execution backend (`auto`, `local`, `wsl`, `docker`, `daemon`).
        #[arg(long, default_value = "auto")]
        runner: String,
        /// Remote `CPW1` daemon address when `--runner daemon` is selected.
        #[arg(long, default_value = "127.0.0.1:9477")]
        daemon_addr: String,
        /// VirtIO/shared watch-dir path for `CPW1` daemon offload on CellOS.
        #[arg(long)]
        watch_dir: Option<PathBuf>,
        /// HMAC-SHA256 worker key for verifying remote `CPW1` daemon replies (defaults to `CELLPROOF_WORKER_KEY` when set).
        #[arg(long)]
        worker_key: Option<String>,
        /// Output directory for compiled binaries.
        #[arg(long, default_value = "dist")]
        out_dir: PathBuf,
        /// Optional output path for the generated `ProofReceipt` JSON.
        #[arg(long)]
        out: Option<PathBuf>,
        /// Refuse trivial `WeakSpec` postconditions.
        #[arg(long)]
        strict_spec: bool,
        /// Also run source-level prover (Verus/Kani/ESBMC/CN/Zean) before compilation.
        #[arg(long)]
        verify_source: bool,
        #[arg(long)]
        json: bool,
    },
    /// Inspect and verify any ELF64, PE32+ (Windows), or Mach-O 64 (macOS) binary (`B1` + optional `B2`).
    InspectBin {
        /// Path to the binary artifact (`.exe`, `.dll`, `.so`, `.dylib`, ELF, Mach-O).
        binary: PathBuf,
        /// Target function symbol name to inspect/verify.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Optional `.spec.toml` to run automated B2 machine-code SMT `QF_BV` verification.
        #[arg(long)]
        spec: Option<PathBuf>,
        /// Expected target triple (`windows-x64`, `linux-x64`, `macos-arm64`, etc.).
        #[arg(long)]
        target: Option<String>,
        /// Require NX/DEP and PIE/ASLR security hardening flags to pass.
        #[arg(long)]
        require_hardening: bool,
        /// Refuse trivial `WeakSpec` postconditions during B2 verification.
        #[arg(long)]
        strict_spec: bool,
        /// Run Zero-Spec Machine-Code Symbolic Bug Hunting directly over the binary (`v0.25.0`).
        #[arg(long)]
        hunt: bool,
        /// Bounded loop unwind depth when `--hunt` is active (default 16).
        #[arg(long, default_value_t = 16)]
        unwind: u32,
        /// Execution backend (`local`, `wsl`, `docker`).
        #[arg(long, default_value = "local")]
        runner: String,
        #[arg(long)]
        json: bool,
    },
    /// Sign a verified ELF64 / PE32+ / Mach-O 64 binary with an Ed25519 `CPRF` v2 PCE attestation.
    SignBin {
        /// Path to the binary artifact to sign.
        binary: PathBuf,
        /// Optional `ProofReceipt` JSON if the binary does not yet have an embedded `CPRF` v1 note.
        #[arg(long)]
        receipt: Option<PathBuf>,
        /// Output path for the signed binary (defaults to updating `binary` in place).
        #[arg(long)]
        out: Option<PathBuf>,
        /// Path to passphrase-encrypted Ed25519 private key file.
        #[arg(long)]
        key: Option<PathBuf>,
        /// Read key passphrase from this environment variable.
        #[arg(long)]
        passphrase_env: Option<String>,
        /// Read key passphrase from stdin.
        #[arg(long)]
        passphrase_stdin: bool,
        #[arg(long)]
        json: bool,
    },
    /// Verify an Ed25519-signed `CPRF` v2 Proof-Carrying Executable (CellOS ELF Loader exec gate).
    VerifyBin {
        /// Path to the signed binary artifact.
        binary: PathBuf,
        /// Trusted `.cellproof/maintainer.pub` hex public key file (supports multiple keys).
        #[arg(long)]
        pubkey: PathBuf,
        /// Optional Key Revocation List file (auto-discovers `.cellproof/revoked.pub` when omitted).
        #[arg(long)]
        revoked: Option<PathBuf>,
        /// Minimum required assurance level (`V1`, `V2`, `V3`, `V4`).
        #[arg(long)]
        require: Option<String>,
        /// Permit `PartialVerified` binaries when explicitly admitted.
        #[arg(long)]
        allow_partial: bool,
        #[arg(long)]
        json: bool,
    },
    /// Auto-CEGIS structured diagnostics and bounded repair loops for AI coding agents.
    Cegis {
        #[command(subcommand)]
        action: CegisAction,
    },
    /// Verify an entire workspace (`cellproof.toml` or `.agents/specs/*.spec.toml`) with incremental Merkle proof caching.
    Check {
        /// Optional path to `cellproof.toml` manifest (defaults to `<root>/cellproof.toml` or auto-discovery).
        #[arg(long)]
        manifest: Option<PathBuf>,
        /// Workspace root directory.
        #[arg(long, default_value = ".")]
        root: PathBuf,
        /// Minimum assurance level required across targets (`V1`, `V2`, `V3`, `V4`).
        #[arg(long)]
        require: Option<String>,
        /// Bypass incremental proof cache and re-verify all targets.
        #[arg(long, alias = "no-cache")]
        force: bool,
        /// Sign built binary targets with Ed25519 `CPRF` v2 PCE attestations.
        #[arg(long)]
        sign: bool,
        /// Path to passphrase-encrypted Ed25519 signing key (used with `--sign`).
        #[arg(long)]
        key: Option<PathBuf>,
        /// Read signing key passphrase from this environment variable.
        #[arg(long)]
        passphrase_env: Option<String>,
        /// Read signing key passphrase from stdin.
        #[arg(long)]
        passphrase_stdin: bool,
        /// Permit `PartialVerified` targets when explicitly admitted.
        #[arg(long)]
        allow_partial: bool,
        /// Refuse trivial `WeakSpec` postconditions.
        #[arg(long)]
        strict_spec: bool,
        /// Only re-verify targets whose source closure or spec changed in git (unaffected targets use validated receipts).
        #[arg(long)]
        changed: bool,
        /// Git revision to diff against for `--changed` (implies `--changed`, e.g. `HEAD~1`, `origin/main`).
        #[arg(long)]
        base: Option<String>,
        /// Optional shared content-addressed proof cache directory (falls back to `CELLPROOF_CACHE_DIR`).
        #[arg(long)]
        cache_dir: Option<PathBuf>,
        /// Maximum parallel worker threads (defaults to host cores capped at 8).
        #[arg(short = 'j', long)]
        jobs: Option<usize>,
        /// Output format (`text`, `json`, `sarif`, `junit`).
        #[arg(long, default_value = "text")]
        format: String,
        /// Continuously watch workspace files and incrementally re-verify on changes.
        #[arg(long)]
        watch: bool,
        /// Watch polling interval in milliseconds (used with `--watch`).
        #[arg(long, default_value_t = 500)]
        poll_ms: u64,
        /// Optional maximum watch cycles before exiting (for CI/tests).
        #[arg(long)]
        max_cycles: Option<usize>,
        #[arg(long)]
        json: bool,
    },
    /// Automatically infer mathematically pre-verified `.spec.toml` draft contracts (`V2` + witnesses) for human review.
    InferSpec {
        /// Source file to inspect (Rust, Zig, C, C++, Python, TypeScript).
        entry: PathBuf,
        /// Override source language (`rust`, `zig`, `c`, `cpp`, `python`, `typescript`).
        #[arg(long)]
        lang: Option<String>,
        /// Restrict contract mining to a single function name.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Optional output `.spec.toml` draft path (Spec-Guard blocks AI from writing `.agents/specs/**`).
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        json: bool,
    },
    /// Cross-platform Rust-native Spec-Guard & Receipt enforcement gates (zero bash/python deps).
    Gate {
        #[command(subcommand)]
        action: GateAction,
    },
    /// Universal OS & AI Agent integration installer (CellOS, Haily, Omy, Claude, OpenCode, Cursor, Codex, Antigravity).
    Agent {
        #[command(subcommand)]
        action: AgentAction,
    },
    /// Run workspace diagnostics: config, Spec-Guard lock/quorum/revocation, receipt coverage, hooks, and toolchains.
    Doctor {
        /// Workspace root directory.
        #[arg(long, default_value = ".")]
        root: PathBuf,
        #[arg(long)]
        json: bool,
    },
    /// Inspect installed cross-compilers, formal verifiers, and cross-target readiness.
    Toolchain {
        #[command(subcommand)]
        action: ToolchainAction,
    },
    /// Internal Pure-Rust Zig cross-linker shim invoked by `rustc`/`cargo` (sanitizes ld64/ELF flags).
    #[command(hide = true)]
    ZigLd {
        #[arg(long)]
        target: String,
        #[arg(long)]
        no_llvm: bool,
        #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
        args: Vec<String>,
    },
    /// Generate concrete positive & boundary input witnesses for human review before locking a spec.
    ExplainSpec {
        spec: PathBuf,
        /// Optional single function name filter for multi-function specs.
        #[arg(long = "fn")]
        function: Option<String>,
        #[arg(long, default_value_t = 3)]
        count: usize,
        #[arg(long)]
        json: bool,
    },
    /// Run an AI agent or command inside an OS-level Spec-Guard sandbox with post-run attestation.
    Sandbox {
        /// Workspace root directory whose protected trust-root paths are mounted read-only.
        #[arg(long, default_value = ".")]
        root: PathBuf,
        /// Fail closed (exit 2) if neither Linux `bwrap` nor macOS `sandbox-exec` is available.
        #[arg(long)]
        strict: bool,
        #[arg(long)]
        json: bool,
        /// Command and arguments to execute inside the sandbox (after `--`).
        #[arg(last = true, required = true)]
        command: Vec<String>,
    },
    /// Inspect and verify freshness/assurance of a `ProofReceipt` JSON or `.note.cellproof` ELF.
    Receipt {
        target: PathBuf,
        #[arg(long, default_value = ".")]
        root: PathBuf,
        #[arg(long)]
        lock: Option<PathBuf>,
        #[arg(long)]
        pubkey: Option<PathBuf>,
        #[arg(long)]
        require: Option<String>,
        #[arg(long)]
        allow_partial: bool,
        #[arg(long)]
        json: bool,
    },
    /// Run the Rust `CPW1` formal verification worker daemon (TCP and/or `--watch-dir`).
    Daemon {
        #[arg(long, default_value = "127.0.0.1")]
        host: String,
        #[arg(long, default_value_t = 9477)]
        port: u16,
        /// Transport mode: `tcp`, `virtio-dir`, or `both` (defaults to `virtio-dir` when `--watch-dir` is set, else `tcp`).
        #[arg(long)]
        transport: Option<String>,
        #[arg(long)]
        watch_dir: Option<PathBuf>,
        /// HMAC-SHA256 signing key for `worker_sig_tag` (defaults to `CELLPROOF_WORKER_KEY`).
        #[arg(long)]
        worker_key: Option<String>,
        /// Explicitly allow the built-in insecure development HMAC key (local dev/tests only).
        #[arg(long)]
        dev_insecure_key: bool,
        /// Handle one request/watch-dir pass and exit (for deterministic tests).
        #[arg(long)]
        once: bool,
    },
    /// Zero-Spec Symbolic Bug Hunter: proves absence of panics/overflows/OOB/UB or reports exact crashing lines (`v0.18.0`).
    Hunt {
        /// Source files or directories to scan (default: `.`).
        #[arg(default_value = ".")]
        paths: Vec<PathBuf>,
        /// Override source language (`rust`, `zig`, `c`, `cpp`, `python`, `typescript`).
        #[arg(long)]
        lang: Option<String>,
        /// Restrict analysis to a single function name.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Bounded loop unwind depth (default 16).
        #[arg(long, default_value_t = 16)]
        unwind: u32,
        /// Per-function solver timeout in milliseconds (default 8000).
        #[arg(long, default_value_t = 8000)]
        timeout_ms: u32,
        /// Number of parallel worker threads.
        #[arg(short = 'j', long)]
        jobs: Option<usize>,
        /// Output format: `text`, `json`, or `sarif` (SARIF 2.1.0 for GitHub Code Scanning).
        #[arg(long, default_value = "text")]
        format: String,
        #[arg(long)]
        json: bool,
    },
    /// Hybrid Dynamic Spec-Guided Property Fuzzer + `ASAN`/`UBSAN` (probabilistic `V1` max; NEVER `V2+`, `v0.20.0`).
    Fuzz {
        /// Source entry file (`.c`, `.cpp`, `.rs`, `.zig`, `.py`).
        entry: PathBuf,
        /// Optional `.spec.toml` contract to seed boundary witnesses and check `requires`/`ensures`.
        #[arg(long)]
        spec: Option<PathBuf>,
        /// Target function name to fuzz.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Override language (`c`, `cpp`, `rust`, `zig`, `python`).
        #[arg(long)]
        lang: Option<String>,
        /// Number of fuzzing iterations (default 1000).
        #[arg(long, default_value_t = 1000)]
        runs: usize,
        /// Deterministic PRNG seed (default `0xce11_0020`).
        #[arg(long, default_value_t = 0xce11_0020)]
        seed: u64,
        /// Sanitizer mode for C/C++: `auto`, `address,undefined`, or `none`.
        #[arg(long, default_value = "auto")]
        sanitizer: String,
        #[arg(long)]
        json: bool,
    },
    /// Run the zero-dependency Pure Safe-Rust Language Server Protocol (LSP) stdio server for IDE diagnostics & hover.
    Lsp {
        /// Workspace root directory (overridden by LSP `rootUri`/`rootPath` when left at `.`).
        #[arg(long, default_value = ".")]
        root: PathBuf,
    },
    /// Optional thin host-pinned stdio JSON-RPC MCP server (`--features mcp`).
    #[cfg(feature = "mcp")]
    Mcp {
        /// Project root pinned by the host (cannot be overridden by AI via JSON-RPC).
        #[arg(long)]
        project_root: PathBuf,
        /// Signed `spec.lock` pinned by the host.
        #[arg(long)]
        lock: PathBuf,
        /// Trusted `.cellproof/maintainer.pub` pinned by the host.
        #[arg(long)]
        pubkey: PathBuf,
        /// Optional Key Revocation List pinned by the host.
        #[arg(long)]
        revoked: Option<PathBuf>,
        /// Minimum distinct valid maintainer signatures required (`M-of-N`) pinned by the host.
        #[arg(long)]
        threshold: Option<usize>,
        /// Enforce `--strict-spec` WeakSpec rejection (pinned by the host; accepts `--strict-spec=true|false`).
        #[arg(long, default_value_t = true, action = clap::ArgAction::Set)]
        strict_spec: bool,
    },
}

#[derive(Subcommand)]
enum GateAction {
    /// Enforce Spec-Guard on stdin tool-call JSON (exits 2 when blocking protected mutations).
    PreTool,
    /// Enforce signed `spec.lock` and fresh `V2+` receipts before agent task completion.
    Stop {
        #[arg(long, default_value = ".")]
        root: PathBuf,
        #[arg(long)]
        lock: Option<PathBuf>,
        #[arg(long)]
        pubkey: Option<PathBuf>,
        #[arg(long)]
        receipts_dir: Option<PathBuf>,
        #[arg(long, default_value = "V2")]
        require: String,
    },
    /// Enforce signed `spec.lock` and fresh receipts during `git commit`.
    PreCommit {
        #[arg(long, default_value = ".")]
        root: PathBuf,
        #[arg(long, default_value = "V2")]
        require: String,
    },
}

#[derive(Subcommand)]
enum AgentAction {
    /// List all supported OS and AI agent integrations.
    List {
        #[arg(long)]
        json: bool,
    },
    /// Install skills and cross-platform Rust-native hooks for one or more targets.
    Install {
        /// Target(s): `cellos`, `haily`, `omy`, `opencode`, `claude`, `codex`, `antigravity`, `cursor`, `git`, or `all`.
        #[arg(long, default_value = "all")]
        target: String,
        /// Workspace root directory.
        #[arg(default_value = ".")]
        dir: PathBuf,
        #[arg(long)]
        json: bool,
    },
}

#[derive(Subcommand)]
enum ToolchainAction {
    /// Probe installed compilers (`zig`, `rustc`, `clang`) and formal verifiers (`z3`, `lean`, `verus`, `esbmc`, `crosshair`).
    Status {
        #[arg(long)]
        json: bool,
    },
    /// Display the full Windows/Linux/macOS/CellOS cross-compilation target matrix and readiness.
    Targets {
        #[arg(long)]
        json: bool,
    },
    /// Install or plan a portable Zero-LLVM / verifier toolchain pack (`~/.cellproof/toolchains` or CellOS `/system/toolchains`).
    Install {
        /// Profile (`zero-llvm`, `verifiers`, `all`).
        #[arg(long, default_value = "zero-llvm")]
        profile: String,
        /// Shorthand for `--profile zero-llvm`.
        #[arg(long)]
        zero_llvm: bool,
        /// Explicit installation root directory.
        #[arg(long)]
        dir: Option<PathBuf>,
        /// Install into CellOS Tier-2 system path (`/system/toolchains`).
        #[arg(long)]
        cellos_system: bool,
        /// Local `.tar.gz` bundle or directory to unpack.
        #[arg(long)]
        bundle: Option<PathBuf>,
        /// HTTPS URL of a verified `.tar.gz` bundle (requires `--sha256`).
        #[arg(long)]
        url: Option<String>,
        /// Expected SHA-256 hex digest of `--bundle` or `--url`.
        #[arg(long)]
        sha256: Option<String>,
        /// Plan and inspect without writing files.
        #[arg(long)]
        dry_run: bool,
        #[arg(long)]
        json: bool,
    },
    /// Package a local directory of toolchain binaries into a verified `.tar.gz` bundle.
    Pack {
        /// Source directory containing toolchain binaries (no symlinks allowed).
        source_dir: PathBuf,
        /// Destination `.tar.gz` archive path.
        #[arg(long)]
        out: PathBuf,
        #[arg(long)]
        json: bool,
    },
}

#[derive(Subcommand)]
enum CegisAction {
    /// Emit a structured JSON `CegisFeedbackPacket` with concrete counterexamples & repair directives.
    Diagnose {
        /// Source entry file or compiled binary.
        entry: PathBuf,
        /// Human-authored specification file (`.spec.toml`).
        #[arg(long)]
        spec: PathBuf,
        /// Optional compiled binary to diagnose via B2 `QF_BV`.
        #[arg(long)]
        binary: Option<PathBuf>,
        /// Optional signed `spec.lock` to verify first.
        #[arg(long)]
        lock: Option<PathBuf>,
        /// Trusted `.cellproof/maintainer.pub` for `--lock`.
        #[arg(long)]
        pubkey: Option<PathBuf>,
        /// Override source language.
        #[arg(long)]
        lang: Option<String>,
        /// Override target function name.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Refuse trivial `WeakSpec` postconditions.
        #[arg(long)]
        strict_spec: bool,
        /// Current CEGIS iteration number for packet metadata.
        #[arg(long, default_value_t = 1)]
        iteration: u32,
        /// Maximum CEGIS iterations for packet metadata.
        #[arg(long, default_value_t = 5)]
        max_iters: u32,
        #[arg(long)]
        json: bool,
    },
    /// Run a bounded autonomous CEGIS synthesis & verification loop with automatic rollback on failure.
    Run {
        /// Source entry file to iteratively repair.
        entry: PathBuf,
        /// Human-authored specification file (`.spec.toml`).
        #[arg(long)]
        spec: PathBuf,
        /// External synthesizer command reading `{"source", "feedback"}` on stdin and printing candidate source on stdout.
        #[arg(long)]
        agent_cmd: String,
        /// Optional signed `spec.lock` to verify first.
        #[arg(long)]
        lock: Option<PathBuf>,
        /// Trusted `.cellproof/maintainer.pub` for `--lock`.
        #[arg(long)]
        pubkey: Option<PathBuf>,
        /// Override source language.
        #[arg(long)]
        lang: Option<String>,
        /// Override target function name.
        #[arg(long = "fn")]
        function: Option<String>,
        /// Target triple for FastNative compilation + B2 verification.
        #[arg(long)]
        target: Option<String>,
        /// Directory for temporary compiled artifacts.
        #[arg(long, default_value = "dist/cegis")]
        out_dir: PathBuf,
        /// Optional output path for the validated `ProofReceipt` JSON.
        #[arg(long)]
        out: Option<PathBuf>,
        /// Maximum CEGIS repair iterations (1..=16).
        #[arg(long, default_value_t = 5)]
        max_iters: u32,
        /// Disable FastNative binary B2 verification (source-only languages).
        #[arg(long)]
        no_binary: bool,
        /// Refuse trivial `WeakSpec` postconditions.
        #[arg(long)]
        strict_spec: bool,
        /// Do not restore original source file if all iterations fail.
        #[arg(long)]
        no_rollback: bool,
        #[arg(long)]
        json: bool,
    },
}

fn cmd_init(lang: &str, dir: &std::path::Path) -> ExitCode {
    let specs_dir = dir.join(".agents/specs");
    let cfg_dir = dir.join(".cellproof");
    if let Err(e) =
        std::fs::create_dir_all(&specs_dir).and_then(|_| std::fs::create_dir_all(&cfg_dir))
    {
        eprintln!("cellproof init: {e}");
        return ExitCode::from(1);
    }
    let sample_spec = specs_dir.join("example.spec.toml");
    if !sample_spec.exists() {
        let body = format!(
            "target = \"example\"\nlanguage = \"{lang}\"\nfunction = \"example_fn\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000\"\nensures = \"result == x + 1\"\n\n[params]\nx = \"u64\"\n"
        );
        if let Err(e) = std::fs::write(&sample_spec, body) {
            eprintln!("cellproof init: {e}");
            return ExitCode::from(1);
        }
    }
    let manifest_path = dir.join("cellproof.toml");
    if !manifest_path.exists() {
        let ext = match lang.to_ascii_lowercase().as_str() {
            "rust" | "rs" => "rs",
            "zig" => "zig",
            "c" => "c",
            "cpp" | "c++" => "cpp",
            "python" | "py" => "py",
            "typescript" | "ts" => "ts",
            _ => "rs",
        };
        let is_bin = cellproof_core::binary::is_compiled_binary_language(lang);
        let manifest_body = format!(
            "[workspace]\nname = \"cellproof-project\"\nrequire = \"V2\"\nreceipts_dir = \".agents/receipts\"\nstrict_spec = true\n\n[[target]]\nname = \"example\"\nentry = \"src/example.{ext}\"\nspec = \".agents/specs/example.spec.toml\"\nlanguage = \"{lang}\"\nbuild = {is_bin}\n"
        );
        if let Err(e) = std::fs::write(&manifest_path, manifest_body) {
            eprintln!("cellproof init: {e}");
            return ExitCode::from(1);
        }
    }
    println!(
        "Initialized CellProof workspace in {} (language={lang}, spec={}, manifest={})",
        dir.display(),
        sample_spec.display(),
        manifest_path.display()
    );
    ExitCode::SUCCESS
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match cli.command {
        Commands::Init { lang, dir } => cmd_init(&lang, &dir),
        Commands::Keygen {
            out,
            pubkey,
            passphrase_env,
            passphrase_stdin,
        } => cmd_lock::run_keygen(out, pubkey, passphrase_env, passphrase_stdin),
        Commands::LockSpec {
            specs,
            out,
            root,
            sign,
            cosign,
            key,
            ssh_key,
            passphrase_env,
            passphrase_stdin,
        } => cmd_lock::run_lock_spec(
            specs,
            out,
            root,
            sign,
            cosign,
            key,
            ssh_key,
            passphrase_env,
            passphrase_stdin,
        ),
        Commands::VerifyLock {
            lock,
            pubkey,
            ssh_allowed_signers,
            revoked,
            threshold,
            root,
            json,
        } => cmd_lock::run_verify_lock(
            &lock,
            pubkey.as_deref(),
            ssh_allowed_signers.as_deref(),
            revoked.as_deref(),
            threshold,
            &root,
            json,
        ),
        Commands::RevokeKey {
            pubkey_hex,
            pubkey_file,
            revoked_file,
            reason,
        } => cmd_lock::run_revoke_key(pubkey_hex, pubkey_file, revoked_file, reason),
        Commands::Scan { lang, json, files } => cmd_scan::run_scan(lang.as_deref(), json, &files),
        Commands::Verify {
            entry,
            spec,
            binary,
            residuals,
            manual_lean,
            lock,
            pubkey,
            lang,
            function,
            runner,
            strict_spec,
            allow_partial,
            v4_auto,
            out,
            json,
        } => cmd_verify::run_verify(cmd_verify::VerifyCliOpts {
            entry,
            spec,
            binary,
            residuals,
            manual_lean,
            lock,
            pubkey,
            lang,
            function,
            runner,
            strict_spec,
            allow_partial,
            v4_auto,
            out,
            json,
        }),
        Commands::Build {
            entry,
            targets,
            all_platforms,
            lang,
            kind,
            mode,
            backend,
            strict_zero_llvm,
            release,
            sign,
            key,
            passphrase_env,
            passphrase_stdin,
            spec,
            lock,
            pubkey,
            function,
            runner,
            daemon_addr,
            watch_dir,
            worker_key,
            out_dir,
            out,
            strict_spec,
            verify_source,
            json,
        } => cmd_build::run_build(cmd_build::BuildCliOpts {
            entry,
            targets,
            all_platforms,
            lang,
            kind,
            mode,
            backend,
            strict_zero_llvm,
            release,
            sign,
            key,
            passphrase_env,
            passphrase_stdin,
            spec,
            lock,
            pubkey,
            function,
            runner,
            daemon_addr,
            watch_dir,
            worker_key,
            out_dir,
            receipt_out: out,
            strict_spec,
            verify_source,
            json,
        }),
        Commands::InspectBin {
            binary,
            function,
            spec,
            target,
            require_hardening,
            strict_spec,
            hunt,
            unwind,
            runner,
            json,
        } => cmd_binary::run_inspect_bin(cmd_binary::InspectBinOpts {
            binary,
            function,
            spec,
            target,
            require_hardening,
            strict_spec,
            hunt,
            unwind,
            runner,
            json,
        }),
        Commands::SignBin {
            binary,
            receipt,
            out,
            key,
            passphrase_env,
            passphrase_stdin,
            json,
        } => cmd_binary::run_sign_bin(cmd_binary::SignBinOpts {
            binary,
            receipt,
            out,
            key,
            passphrase_env,
            passphrase_stdin,
            json,
        }),
        Commands::VerifyBin {
            binary,
            pubkey,
            revoked,
            require,
            allow_partial,
            json,
        } => cmd_binary::run_verify_bin(cmd_binary::VerifyBinOpts {
            binary,
            pubkey,
            revoked,
            require,
            allow_partial,
            json,
        }),
        Commands::Cegis { action } => match action {
            CegisAction::Diagnose {
                entry,
                spec,
                binary,
                lock,
                pubkey,
                lang,
                function,
                strict_spec,
                iteration,
                max_iters,
                json,
            } => cmd_cegis::run_cegis_diagnose(cmd_cegis::CegisDiagnoseCliOpts {
                entry,
                spec,
                binary,
                lock,
                pubkey,
                lang,
                function,
                strict_spec,
                iteration,
                max_iters,
                json,
            }),
            CegisAction::Run {
                entry,
                spec,
                agent_cmd,
                lock,
                pubkey,
                lang,
                function,
                target,
                out_dir,
                out,
                max_iters,
                no_binary,
                strict_spec,
                no_rollback,
                json,
            } => cmd_cegis::run_cegis_run(cmd_cegis::CegisRunCliOpts {
                entry,
                spec,
                agent_cmd,
                lock,
                pubkey,
                lang,
                function,
                target,
                out_dir,
                receipt_out: out,
                max_iters,
                verify_binary: !no_binary,
                strict_spec,
                no_rollback,
                json,
            }),
        },
        Commands::Check {
            manifest,
            root,
            require,
            force,
            sign,
            key,
            passphrase_env,
            passphrase_stdin,
            allow_partial,
            strict_spec,
            changed,
            base,
            cache_dir,
            jobs,
            format,
            watch,
            poll_ms,
            max_cycles,
            json,
        } => cmd_check::run_check(cmd_check::CheckCliOpts {
            manifest,
            root,
            require,
            force,
            sign,
            key,
            passphrase_env,
            passphrase_stdin,
            allow_partial,
            strict_spec,
            changed,
            base,
            cache_dir,
            jobs,
            format,
            watch,
            poll_ms,
            max_cycles,
            json,
        }),
        Commands::InferSpec {
            entry,
            lang,
            function,
            out,
            json,
        } => cmd_infer::run_infer_spec(cmd_infer::InferSpecCliOpts {
            entry,
            lang,
            function,
            out,
            json,
        }),
        Commands::Gate { action } => match action {
            GateAction::PreTool => cmd_gate::run_gate_pre_tool(),
            GateAction::Stop {
                root,
                lock,
                pubkey,
                receipts_dir,
                require,
            } => cmd_gate::run_gate_stop(root, lock, pubkey, receipts_dir, require),
            GateAction::PreCommit { root, require } => cmd_gate::run_gate_pre_commit(root, require),
        },
        Commands::Agent { action } => match action {
            AgentAction::List { json } => cmd_agent::run_agent_list(json),
            AgentAction::Install { target, dir, json } => {
                cmd_agent::run_agent_install(target, dir, json)
            }
        },
        Commands::Doctor { root, json } => cmd_doctor::run_doctor(root, json),
        Commands::Toolchain { action } => match action {
            ToolchainAction::Status { json } => cmd_toolchain::run_toolchain_status(json),
            ToolchainAction::Targets { json } => cmd_toolchain::run_toolchain_targets(json),
            ToolchainAction::Install {
                profile,
                zero_llvm,
                dir,
                cellos_system,
                bundle,
                url,
                sha256,
                dry_run,
                json,
            } => cmd_toolchain::run_toolchain_install(
                profile,
                zero_llvm,
                dir,
                cellos_system,
                bundle,
                url,
                sha256,
                dry_run,
                json,
            ),
            ToolchainAction::Pack {
                source_dir,
                out,
                json,
            } => cmd_toolchain::run_toolchain_pack(source_dir, out, json),
        },
        Commands::ZigLd {
            target,
            no_llvm,
            args,
        } => {
            let filtered =
                cellproof_engine::compiler::filter_zig_linker_args(&target, no_llvm, &args);
            match std::process::Command::new("zig").args(&filtered).status() {
                Ok(st) => ExitCode::from(st.code().unwrap_or(1) as u8),
                Err(e) => {
                    eprintln!("cellproof zig-ld: failed to spawn zig: {e}");
                    ExitCode::from(1)
                }
            }
        }
        Commands::ExplainSpec {
            spec,
            function,
            count,
            json,
        } => cmd_explain::run_explain(&spec, function.as_deref(), count, json),
        Commands::Sandbox {
            root,
            strict,
            json,
            command,
        } => cmd_sandbox::run_sandbox(cmd_sandbox::SandboxCliOpts {
            root,
            strict,
            json,
            command,
        }),
        Commands::Receipt {
            target,
            root,
            lock,
            pubkey,
            require,
            allow_partial,
            json,
        } => cmd_receipt::run_receipt(
            &target,
            &root,
            lock.as_deref(),
            pubkey.as_deref(),
            require.as_deref(),
            allow_partial,
            json,
        ),
        Commands::Daemon {
            host,
            port,
            transport,
            watch_dir,
            worker_key,
            dev_insecure_key,
            once,
        } => daemon::run_daemon(daemon::DaemonOpts {
            host,
            port,
            transport,
            watch_dir,
            worker_key,
            dev_insecure_key,
            once,
        }),
        Commands::Hunt {
            paths,
            lang,
            function,
            unwind,
            timeout_ms,
            jobs,
            format,
            json,
        } => cmd_hunt::run_hunt(cmd_hunt::HuntCliOpts {
            paths,
            lang,
            function,
            unwind,
            timeout_ms,
            jobs,
            format,
            json,
        }),
        Commands::Fuzz {
            entry,
            spec,
            function,
            lang,
            runs,
            seed,
            sanitizer,
            json,
        } => cmd_fuzz::run_fuzz(cmd_fuzz::FuzzCliOpts {
            entry,
            spec,
            function,
            lang,
            runs,
            seed,
            sanitizer,
            json,
        }),
        Commands::Lsp { root } => cmd_lsp::run_lsp(root),
        #[cfg(feature = "mcp")]
        Commands::Mcp {
            project_root,
            lock,
            pubkey,
            revoked,
            threshold,
            strict_spec,
        } => mcp::run_mcp_stdio(mcp::McpPinnedConfig {
            project_root,
            lock,
            pubkey,
            revoked,
            threshold,
            strict_spec,
        }),
    }
}

#[cfg(test)]
mod cli_tests;
