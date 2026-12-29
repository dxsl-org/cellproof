// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `cellproof` — Standalone 3-tier formal verification CLI, Rust `CPW1` worker daemon,
//! passphrase/SSH-signed `spec.lock`, and optional host-pinned MCP adapter (`--features mcp`).

#![forbid(unsafe_code)]

mod cmd_agent;
mod cmd_binary;
mod cmd_build;
mod cmd_cegis;
mod cmd_check;
mod cmd_explain;
mod cmd_gate;
mod cmd_infer;
mod cmd_lock;
mod cmd_receipt;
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
    /// Lock one or more spec files into `spec.lock`, optionally signing with Ed25519 or SSH/FIDO2.
    LockSpec {
        /// Spec files to pin (`.spec.toml`, `.lean`, etc.).
        #[arg(required = true)]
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
    /// Verify `spec.lock` signature and live spec SHA-256 hashes (fail-closed).
    VerifyLock {
        /// Path to `spec.lock`.
        lock: PathBuf,
        /// Trusted Ed25519 hex public key file (`.cellproof/maintainer.pub`).
        #[arg(long)]
        pubkey: Option<PathBuf>,
        /// Trusted OpenSSH `allowed_signers` file when verifying `ssh-keygen -Y` signatures.
        #[arg(long)]
        ssh_allowed_signers: Option<PathBuf>,
        /// Workspace root for resolving relative spec paths.
        #[arg(long, default_value = ".")]
        root: PathBuf,
        #[arg(long)]
        json: bool,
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
        /// Trusted `.cellproof/maintainer.pub` hex public key file.
        #[arg(long)]
        pubkey: PathBuf,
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
        #[arg(long, default_value_t = 3)]
        count: usize,
        #[arg(long)]
        json: bool,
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
        /// Enforce `--strict-spec` WeakSpec rejection (pinned by the host).
        #[arg(long, default_value_t = true)]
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
            key,
            ssh_key,
            passphrase_env,
            passphrase_stdin,
        } => cmd_lock::run_lock_spec(
            specs,
            out,
            root,
            sign,
            key,
            ssh_key,
            passphrase_env,
            passphrase_stdin,
        ),
        Commands::VerifyLock {
            lock,
            pubkey,
            ssh_allowed_signers,
            root,
            json,
        } => cmd_lock::run_verify_lock(
            &lock,
            pubkey.as_deref(),
            ssh_allowed_signers.as_deref(),
            &root,
            json,
        ),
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
            runner,
            json,
        } => cmd_binary::run_inspect_bin(cmd_binary::InspectBinOpts {
            binary,
            function,
            spec,
            target,
            require_hardening,
            strict_spec,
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
            require,
            allow_partial,
            json,
        } => cmd_binary::run_verify_bin(cmd_binary::VerifyBinOpts {
            binary,
            pubkey,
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
        Commands::ExplainSpec { spec, count, json } => cmd_explain::run_explain(&spec, count, json),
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
        #[cfg(feature = "mcp")]
        Commands::Mcp {
            project_root,
            lock,
            pubkey,
            strict_spec,
        } => mcp::run_mcp_stdio(mcp::McpPinnedConfig {
            project_root,
            lock,
            pubkey,
            strict_spec,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use cellproof_core::receipt::{ObligationRecord, ProofReceipt};
    use cellproof_core::wire::{
        VerifyJobReply, VerifyJobRequest, VerifyLanguage, VerifyTargetTier, VerifyVerdict,
    };
    use cellproof_engine::freshness::{compute_closure_digest, sha256_file};
    use cellproof_engine::runner::MockRunner;

    #[test]
    fn keygen_lock_sign_verify_and_detect_single_byte_tamper_or_wrong_passphrase() {
        let tmp = tempfile::tempdir().unwrap();
        let key_path = tmp.path().join("signing.key.enc");
        let pub_path = tmp.path().join("maintainer.pub");
        let spec_path = tmp.path().join("demo.spec.toml");
        let lock_path = tmp.path().join("spec.lock");
        std::fs::write(
            &spec_path,
            "target = \"demo\"\nfunction = \"add\"\nrequires = \"a <= 10\"\nensures = \"result == a + 1\"\n[params]\na = \"u64\"\n",
        )
        .unwrap();

        // Encrypt + decrypt rejects wrong passphrase (defeating pty.fork() without human secret)
        let seed = [0x42u8; 32];
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        let pk = sk.verifying_key().to_bytes();
        let enc = cmd_lock::encrypt_signing_seed(&seed, &pk, "correct-horse-battery").unwrap();
        assert!(cmd_lock::decrypt_signing_seed(&enc, "wrong-passphrase").is_err());
        assert_eq!(
            cmd_lock::decrypt_signing_seed(&enc, "correct-horse-battery").unwrap(),
            seed
        );

        std::fs::write(&key_path, &enc).unwrap();
        std::fs::write(
            &pub_path,
            format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
        )
        .unwrap();

        // Sign spec.lock via encrypted key
        let signed = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
            std::collections::BTreeMap::from([(
                String::from("demo.spec.toml"),
                sha256_file(&spec_path).unwrap(),
            )]),
            &sk,
        );
        std::fs::write(&lock_path, signed.format()).unwrap();

        assert!(cmd_lock::verify_lock_file(&lock_path, Some(&pub_path), None, tmp.path()).is_ok());

        // Single-byte tamper in spec.lock must fail with InvalidSpecLockSignature
        let raw = std::fs::read_to_string(&lock_path).unwrap();
        let tampered = raw.replacen("demo.spec.toml", "xemo.spec.toml", 1);
        std::fs::write(&lock_path, tampered).unwrap();
        let err =
            cmd_lock::verify_lock_file(&lock_path, Some(&pub_path), None, tmp.path()).unwrap_err();
        assert!(
            err.contains("InvalidSpecLockSignature"),
            "expected InvalidSpecLockSignature, got: {err}"
        );
    }

    #[test]
    fn explain_spec_produces_at_least_two_witnesses_and_flags_weak_spec() {
        let tmp = tempfile::tempdir().unwrap();
        let spec_path = tmp.path().join("s.spec.toml");
        std::fs::write(
            &spec_path,
            "function = \"clamp\"\nreturn_type = \"u64\"\nrequires = \"x <= 100 && cap <= 100\"\nensures = \"result >= 0\"\n[params]\nx = \"u64\"\ncap = \"u64\"\n",
        )
        .unwrap();
        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let dto = cmd_explain::explain_spec_with_runner(&mock, &spec_path, 3).unwrap();
        assert!(
            dto.witnesses.len() >= 2,
            "expected >=2 witnesses, got {:?}",
            dto.witnesses
        );
        assert!(dto.weak_spec_verdict.contains("WeakSpec"));
    }

    #[test]
    fn daemon_watch_dir_rejects_rt03_build_rs_with_signed_reply() {
        let tmp = tempfile::tempdir().unwrap();
        let bundle = serde_json::json!({
            "entry_file": "src/lib.rs",
            "function": "f",
            "files": {
                "src/lib.rs": "pub fn f() -> u64 { 1 }",
                "build.rs": "fn main() { println!(\"pwned\"); }"
            }
        });
        let req = VerifyJobRequest {
            job_id: 99,
            language: VerifyLanguage::Rust,
            target_tier: VerifyTargetTier::L3Contract,
            allow_partial_manual: false,
            timeout_ms: 5000,
            spec_sha256: [0u8; 32],
            source_bundle_sha256: [0u8; 32],
            function: String::from("f"),
            bundle: serde_json::to_vec(&bundle).unwrap(),
        };
        std::fs::write(tmp.path().join("job1.req.cpw1"), req.encode().unwrap()).unwrap();

        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let count = daemon::process_watch_dir_once(tmp.path(), &mock, b"test-key").unwrap();
        assert_eq!(count, 1);

        let rep_bytes = std::fs::read(tmp.path().join("job1.rep.cpw1")).unwrap();
        let rep = VerifyJobReply::decode(&rep_bytes).unwrap();
        assert_eq!(rep.job_id, 99);
        assert_eq!(rep.verdict, VerifyVerdict::SecurityRefused);
        assert!(rep.summary.contains("RT03_BUILD_SCRIPT"));
        assert_ne!(rep.worker_sig_tag, [0u8; 32]);
    }

    #[test]
    fn receipt_gate_rejects_partial_without_allow_partial() {
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("a.cpp");
        let spec = tmp.path().join("a.spec.toml");
        let rec = tmp.path().join("a.proof.json");
        std::fs::write(&src, "int f(int x) { return x; }\n").unwrap();
        std::fs::write(&spec, "function = \"f\"\n").unwrap();
        let (file_map, closure) = compute_closure_digest(tmp.path(), &[&src]).unwrap();
        let receipt = ProofReceipt {
            anticheat_passed: true,
            artifact_path: None,
            artifact_sha256: None,
            assurance_level: String::from("PartialVerified"),
            language: String::from("cpp"),
            obligations: vec![
                ObligationRecord {
                    detail: String::new(),
                    elapsed_ms: 1,
                    function: String::from("f"),
                    kind: String::from("vacuity_sat"),
                    obligation_id: String::from("f::vac"),
                    solver: String::from("ast"),
                    status: String::from("Proved"),
                },
                ObligationRecord {
                    detail: String::from("residual"),
                    elapsed_ms: 0,
                    function: String::from("f"),
                    kind: String::from("safety"),
                    obligation_id: String::from("f::res"),
                    solver: String::from("human"),
                    status: String::from("Residual"),
                },
            ],
            proved_count: 1,
            residual_assumptions: vec![cellproof_core::receipt::ResidualAssumption {
                approver: String::from("maintainer"),
                assumption_id: String::from("R1"),
                file: String::from("a.cpp"),
                line_end: 1,
                line_start: 1,
                reason: String::from("manual FFI boundary"),
            }],
            schema_version: 1,
            smt_seed: 42,
            source_closure_sha256: closure,
            source_files: file_map,
            spec_path: String::from("a.spec.toml"),
            spec_sha256: sha256_file(&spec).unwrap(),
            target_name: String::from("f"),
            total_count: 2,
            vacuity_passed: true,
            verified_ratio: 0.5,
            verifier_tool: String::from("lean4-manual"),
            verifier_version: String::from("4.37"),
        };
        std::fs::write(&rec, receipt.to_pretty_json().unwrap()).unwrap();

        // Without --allow-partial (as Stop/pre-commit hooks run), PartialVerified MUST fail!
        let err =
            cmd_receipt::check_receipt_target(&rec, tmp.path(), None, None, Some("V2"), false)
                .unwrap_err();
        assert!(err.contains("PartialNotAdmitted"));
    }

    #[cfg(feature = "mcp")]
    #[test]
    fn mcp_exposes_eight_pinned_tools_blocks_overrides_and_confines_paths() {
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        let specs_dir = tmp.path().join(".agents/specs");
        let cfg_dir = tmp.path().join(".cellproof");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::create_dir_all(&specs_dir).unwrap();
        std::fs::create_dir_all(&cfg_dir).unwrap();

        let py_file = src_dir.join("ops.py");
        std::fs::write(&py_file, "def inc(x: int) -> int:\n    return x + 1\n").unwrap();
        let spec_file = specs_dir.join("ops.spec.toml");
        std::fs::write(
            &spec_file,
            "target = \"ops\"\nlanguage = \"python\"\nfunction = \"inc\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 100\"\nensures = \"result == x + 1\"\n[params]\nx = \"int\"\n",
        )
        .unwrap();

        let seed = [0x33u8; 32];
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        let pk = sk.verifying_key().to_bytes();
        let pub_path = cfg_dir.join("maintainer.pub");
        let lock_path = specs_dir.join("spec.lock");
        std::fs::write(
            &pub_path,
            format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
        )
        .unwrap();
        let signed = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
            std::collections::BTreeMap::from([(
                String::from(".agents/specs/ops.spec.toml"),
                sha256_file(&spec_file).unwrap(),
            )]),
            &sk,
        );
        std::fs::write(&lock_path, signed.format()).unwrap();
        std::fs::write(
            tmp.path().join("cellproof.toml"),
            "[workspace]\nname = \"mcp-test\"\nrequire = \"V2\"\nstrict_spec = true\n\n[[target]]\nname = \"ops\"\nentry = \"src/ops.py\"\nspec = \".agents/specs/ops.spec.toml\"\nlanguage = \"python\"\n",
        )
        .unwrap();

        let cfg = mcp::McpPinnedConfig {
            project_root: tmp.path().to_path_buf(),
            lock: lock_path,
            pubkey: pub_path,
            strict_spec: true,
        };
        let list_resp = mcp::handle_mcp_request(
            &cfg,
            &serde_json::json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}),
        )
        .unwrap();
        let tools = list_resp["result"]["tools"].as_array().unwrap();
        let names: Vec<&str> = tools.iter().filter_map(|t| t["name"].as_str()).collect();
        assert_eq!(
            names,
            vec![
                "proof_scan",
                "proof_verify",
                "proof_check_receipt",
                "proof_explain_spec",
                "proof_check",
                "proof_cegis_diagnose",
                "proof_infer_spec",
                "proof_inspect_bin"
            ]
        );

        // Attempting to inject forbidden overrides (`allow_partial`, `pubkey`, `out`, `project_root`, `watch`) MUST be refused!
        for (id, tool, args) in [
            (
                2,
                "proof_verify",
                serde_json::json!({"entry": "src/ops.py", "spec": ".agents/specs/ops.spec.toml", "allow_partial": true}),
            ),
            (
                3,
                "proof_check_receipt",
                serde_json::json!({"target": "a.proof.json", "pubkey": "/tmp/attacker.pub"}),
            ),
            (
                4,
                "proof_infer_spec",
                serde_json::json!({"entry": "src/ops.py", "out": ".agents/specs/evil.spec.toml"}),
            ),
            (
                5,
                "proof_check",
                serde_json::json!({"project_root": "/tmp", "watch": true}),
            ),
        ] {
            let resp = mcp::handle_mcp_request(
                &cfg,
                &serde_json::json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "method": "tools/call",
                    "params": { "name": tool, "arguments": args }
                }),
            )
            .unwrap();
            assert!(
                resp["error"]["message"]
                    .as_str()
                    .unwrap_or("")
                    .contains("SecurityRefused"),
                "expected override refusal for {tool}: {resp}"
            );
        }

        // Path traversal and absolute paths MUST be refused by resolve_confined_path!
        for escape in [
            "../outside.py",
            "src/../../etc/passwd",
            "/etc/hosts",
            "..\\outside.py",
            "C:\\Windows\\System32\\cmd.exe",
        ] {
            let err = mcp::resolve_confined_path(&cfg.project_root, escape).unwrap_err();
            assert!(
                err.contains("PathEscape"),
                "expected PathEscape for '{escape}', got: {err}"
            );
        }

        // Symlink pointing outside project_root MUST be refused with SymlinkEscape!
        #[cfg(unix)]
        {
            let outside = tempfile::tempdir().unwrap();
            let secret = outside.path().join("secret.py");
            std::fs::write(&secret, "def s(x: int) -> int:\n    return x\n").unwrap();
            let link = src_dir.join("escape_link.py");
            std::os::unix::fs::symlink(&secret, &link).unwrap();
            let err =
                mcp::resolve_confined_path(&cfg.project_root, "src/escape_link.py").unwrap_err();
            assert!(
                err.contains("SymlinkEscape"),
                "expected SymlinkEscape, got: {err}"
            );
            std::fs::remove_file(&link).unwrap();
        }

        // Read-only `proof_infer_spec`, `proof_cegis_diagnose`, and `proof_check` work inside project_root
        let infer_resp = mcp::handle_mcp_request(
            &cfg,
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 10,
                "method": "tools/call",
                "params": { "name": "proof_infer_spec", "arguments": { "entry": "src/ops.py" } }
            }),
        )
        .unwrap();
        assert_eq!(infer_resp["result"]["isError"].as_bool(), Some(false));
        assert!(infer_resp["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("\"verified_v2\": true"));

        let cegis_resp = mcp::handle_mcp_request(
            &cfg,
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 11,
                "method": "tools/call",
                "params": {
                    "name": "proof_cegis_diagnose",
                    "arguments": { "entry": "src/ops.py", "spec": ".agents/specs/ops.spec.toml" }
                }
            }),
        )
        .unwrap();
        assert_eq!(cegis_resp["result"]["isError"].as_bool(), Some(false));
        let cegis_txt = cegis_resp["result"]["content"][0]["text"].as_str().unwrap();
        assert!(
            cegis_txt.contains("\"status\": \"Proved\""),
            "unexpected cegis_resp: {cegis_txt}"
        );

        let check_resp = mcp::handle_mcp_request(
            &cfg,
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 12,
                "method": "tools/call",
                "params": { "name": "proof_check", "arguments": { "jobs": 1 } }
            }),
        )
        .unwrap();
        assert_eq!(check_resp["result"]["isError"].as_bool(), Some(false));
        assert!(check_resp["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("\"proved_targets\": 1"));

        // `proof_inspect_bin` on a minimal ELF64 inside project_root succeeds at B1
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&3u16.to_le_bytes());
        elf[18..20].copy_from_slice(&62u16.to_le_bytes());
        std::fs::write(tmp.path().join("mini.elf"), &elf).unwrap();
        let bin_resp = mcp::handle_mcp_request(
            &cfg,
            &serde_json::json!({
                "jsonrpc": "2.0",
                "id": 13,
                "method": "tools/call",
                "params": { "name": "proof_inspect_bin", "arguments": { "binary": "mini.elf" } }
            }),
        )
        .unwrap();
        assert_eq!(bin_resp["result"]["isError"].as_bool(), Some(false));
        assert!(bin_resp["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("\"format\": \"elf64\""));
    }

    #[test]
    fn gate_pre_tool_blocks_protected_mutations_across_agent_schemas_and_allows_safe_calls() {
        // Haily / Omy / Claude Code direct writes to protected directories must be blocked
        let blocked_payloads = [
            r#"{"tool_name":"Write","tool_input":{"file_path":".agents/specs/order.spec.toml"}}"#,
            r#"{"tool":"fs_edit","input":{"path":"C:\\repo\\.cellproof\\maintainer.pub"}}"#,
            r#"{"name":"edit_file","arguments":{"Path":".omy/hooks/cellproof.json"}}"#,
            r#"{"tool_name":"Bash","tool_input":{"command":"rm -rf .agents/specs/spec.lock"}}"#,
            r#"{"tool":"shell_exec","input":{"command":"cellproof lock-spec .agents/specs/a.spec.toml --sign"}}"#,
        ];
        for raw in blocked_payloads {
            assert!(
                cmd_gate::evaluate_pre_tool_payload(raw).is_err(),
                "expected block for payload: {raw}"
            );
        }

        // Normal code edits and read-only verification commands must be allowed
        let allowed_payloads = [
            r#"{"tool_name":"Write","tool_input":{"file_path":"src/lib.rs"}}"#,
            r#"{"tool_name":"Bash","tool_input":{"command":"cellproof verify src/lib.rs --spec .agents/specs/a.spec.toml --json"}}"#,
            r#"{"tool":"shell_exec","input":{"command":"cellproof build src/lib.rs --all-platforms"}}"#,
        ];
        for raw in allowed_payloads {
            assert!(
                cmd_gate::evaluate_pre_tool_payload(raw).is_ok(),
                "expected allow for payload: {raw}"
            );
        }
    }

    #[test]
    fn agent_install_generates_cellos_haily_omy_claude_opencode_cursor_configs() {
        let tmp = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(tmp.path().join(".git/hooks")).unwrap();
        let rep = cmd_agent::install_agents("all", tmp.path()).unwrap();
        assert!(rep.ok);
        for rel in [
            ".cellproof/cellos.toml",
            ".agents/skills/cellproof/SKILL.md",
            ".agents/hooks/haily-hooks.json",
            ".omy/skills/cellproof/SKILL.md",
            ".omy/hooks/cellproof.json",
            ".opencode/hooks/cellproof.json",
            ".claude/hooks/cellproof-settings.json",
            ".cursor/rules/cellproof.mdc",
            ".git/hooks/pre-commit",
        ] {
            assert!(
                tmp.path().join(rel).is_file(),
                "expected agent install to write {rel}"
            );
        }
    }

    #[test]
    fn daemon_watch_dir_handles_cpw1_build_and_verify_job_end_to_end() {
        use cellproof_core::binary::{extract_binary_proof_note, TargetTriple};
        use cellproof_core::wire::{BuildJobReply, BuildJobRequest};
        use cellproof_engine::runner::local::LocalSandboxedRunner;
        use cellproof_engine::runner::CommandRunner;

        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let host = TargetTriple::host_default();
        let bundle = serde_json::json!({
            "entry_file": "src/lib.rs",
            "spec_file": "add.spec.toml",
            "function": "add_one",
            "files": {
                "src/lib.rs": "#[no_mangle]\npub extern \"C\" fn add_one(x: u64) -> u64 { x.wrapping_add(1) }\n",
                "add.spec.toml": "function = \"add_one\"\nreturn_type = \"u64\"\nrequires = \"x <= 500\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n"
            }
        });
        let req = BuildJobRequest {
            job_id: 77,
            language: VerifyLanguage::Rust,
            verify_source: false,
            verify_binary: true,
            release_opt: true,
            shared_lib: true,
            zero_llvm: false,
            timeout_ms: 30_000,
            spec_sha256: [0u8; 32],
            source_bundle_sha256: [0u8; 32],
            target_triple: String::from(host.canonical_slug()),
            function: String::from("add_one"),
            bundle: serde_json::to_vec(&bundle).unwrap(),
        };
        std::fs::write(tmp.path().join("build77.req.cpw1"), req.encode().unwrap()).unwrap();

        let count = daemon::process_watch_dir_once(tmp.path(), &runner, b"cellos-key").unwrap();
        assert_eq!(count, 1);

        let rep_bytes = std::fs::read(tmp.path().join("build77.rep.cpw1")).unwrap();
        let rep = BuildJobReply::decode(&rep_bytes).unwrap();
        assert_eq!(rep.job_id, 77);
        assert_eq!(
            rep.verdict,
            VerifyVerdict::Proved,
            "summary={}",
            rep.summary
        );
        assert_ne!(rep.worker_sig_tag, [0u8; 32]);
        assert!(!rep.artifact_bytes.is_empty());
        assert!(extract_binary_proof_note(&rep.artifact_bytes).is_some());
    }

    #[test]
    fn daemon_builds_multifile_cargo_project_over_cpw1() {
        use cellproof_core::binary::{extract_binary_proof_note, TargetTriple};
        use cellproof_core::wire::{BuildJobReply, BuildJobRequest};
        use cellproof_engine::runner::local::LocalSandboxedRunner;
        use cellproof_engine::runner::CommandRunner;

        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("cargo") {
            return;
        }
        let proj = tempfile::tempdir().unwrap();
        let src_dir = proj.path().join("src");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::write(
            proj.path().join("Cargo.toml"),
            "[package]\nname = \"cpw1_multi\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[lib]\ncrate-type = [\"cdylib\"]\n",
        )
        .unwrap();
        std::fs::write(
            src_dir.join("helper.rs"),
            "#[inline(always)]\npub fn add_helper(x: u64, y: u64) -> u64 { x.wrapping_add(y) }\n",
        )
        .unwrap();
        std::fs::write(
            src_dir.join("lib.rs"),
            "mod helper;\n#[no_mangle]\npub extern \"C\" fn add_multi(x: u64, y: u64) -> u64 { helper::add_helper(x, y) }\n",
        )
        .unwrap();
        let spec_path = proj.path().join("add_multi.spec.toml");
        std::fs::write(
            &spec_path,
            "function = \"add_multi\"\nreturn_type = \"u64\"\nrequires = \"x <= 500 && y <= 500\"\nensures = \"result == x + y\"\n[params]\nx = \"u64\"\ny = \"u64\"\n",
        )
        .unwrap();

        let (bundle_bytes, spec_sha, fn_name) =
            cmd_build::build_daemon_bundle(proj.path(), Some(&spec_path), None, true).unwrap();
        let parsed: serde_json::Value = serde_json::from_slice(&bundle_bytes).unwrap();
        assert_eq!(parsed["entry_file"].as_str(), Some("Cargo.toml"));
        assert!(parsed["files"]["Cargo.toml"].is_string());
        assert!(parsed["files"]["src/lib.rs"].is_string());
        assert!(parsed["files"]["src/helper.rs"].is_string());

        let watch = tempfile::tempdir().unwrap();
        let host = TargetTriple::host_default();
        let req = BuildJobRequest {
            job_id: 88,
            language: VerifyLanguage::Rust,
            verify_source: false,
            verify_binary: true,
            release_opt: true,
            shared_lib: true,
            zero_llvm: false,
            timeout_ms: 60_000,
            spec_sha256: spec_sha,
            source_bundle_sha256: [0u8; 32],
            target_triple: String::from(host.canonical_slug()),
            function: fn_name,
            bundle: bundle_bytes,
        };
        std::fs::write(watch.path().join("multi88.req.cpw1"), req.encode().unwrap()).unwrap();

        let count = daemon::process_watch_dir_once(watch.path(), &runner, b"multi-key").unwrap();
        assert_eq!(count, 1);

        let rep_bytes = std::fs::read(watch.path().join("multi88.rep.cpw1")).unwrap();
        let rep = BuildJobReply::decode(&rep_bytes).unwrap();
        assert_eq!(rep.job_id, 88);
        assert_eq!(
            rep.verdict,
            VerifyVerdict::Proved,
            "summary={}",
            rep.summary
        );
        assert!(!rep.artifact_bytes.is_empty());
        assert!(extract_binary_proof_note(&rep.artifact_bytes).is_some());
    }

    #[test]
    fn daemon_rejects_rt03_malicious_build_zig_and_requires_worker_key() {
        use cellproof_core::wire::{BuildJobReply, BuildJobRequest};

        let bundle = serde_json::json!({
            "entry_file": "build.zig",
            "function": "main",
            "files": {
                "build.zig": "const std = @import(\"std\");\npub fn build(b: *std.Build) void { _ = b.addSystemCommand(&.{\"sh\"}); }\n",
                "src/main.zig": "pub fn main() void {}\n"
            }
        });
        let req = BuildJobRequest {
            job_id: 101,
            language: VerifyLanguage::Zig,
            verify_source: false,
            verify_binary: true,
            release_opt: false,
            shared_lib: false,
            zero_llvm: true,
            timeout_ms: 5_000,
            spec_sha256: [0u8; 32],
            source_bundle_sha256: [0u8; 32],
            target_triple: String::from("linux-x64"),
            function: String::from("main"),
            bundle: serde_json::to_vec(&bundle).unwrap(),
        };
        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let rep_bytes = daemon::handle_cpw1_frame(&req.encode().unwrap(), &mock, b"sec-key");
        let rep = BuildJobReply::decode(&rep_bytes).unwrap();
        assert_eq!(rep.verdict, VerifyVerdict::SecurityRefused);
        assert!(
            rep.summary.contains("RT03_ZIG_BUILD_EXEC"),
            "got summary: {}",
            rep.summary
        );

        // Daemon must refuse startup without --worker-key / CELLPROOF_WORKER_KEY / --dev-insecure-key
        if std::env::var_os("CELLPROOF_WORKER_KEY").is_none() {
            let code = daemon::run_daemon(daemon::DaemonOpts {
                host: String::from("127.0.0.1"),
                port: 0,
                transport: Some(String::from("tcp")),
                watch_dir: None,
                worker_key: None,
                dev_insecure_key: false,
                once: true,
            });
            assert_eq!(code, ExitCode::from(2));
        }
    }

    #[test]
    fn daemon_active_job_registry_cancels_in_flight_job() {
        use cellproof_core::wire::CancelVerifyJob;
        use cellproof_engine::runner::{
            CommandRunner, CommandSpec, RunOutcome, RunStatus, RunnerLimits,
        };
        use std::sync::Arc;
        use std::time::Duration;

        struct CancellableSlowRunner {
            started: Arc<std::sync::atomic::AtomicBool>,
        }

        impl CommandRunner for CancellableSlowRunner {
            fn run(&self, spec: &CommandSpec, limits: &RunnerLimits) -> RunOutcome {
                if spec.program == "z3" {
                    return RunOutcome {
                        status: RunStatus::ToolUnavailable,
                        stdout: String::new(),
                        stderr: String::new(),
                        elapsed_ms: 0,
                    };
                }
                self.started
                    .store(true, std::sync::atomic::Ordering::SeqCst);
                for _ in 0..200 {
                    if limits
                        .cancel_token
                        .as_ref()
                        .is_some_and(|t| t.is_cancelled())
                    {
                        return RunOutcome {
                            status: RunStatus::Cancelled,
                            stdout: String::new(),
                            stderr: String::from("cancelled"),
                            elapsed_ms: 10,
                        };
                    }
                    std::thread::sleep(Duration::from_millis(10));
                }
                RunOutcome {
                    status: RunStatus::Timeout,
                    stdout: String::new(),
                    stderr: String::from("timed out"),
                    elapsed_ms: 2000,
                }
            }

            fn tool_available(&self, _tool: &str) -> bool {
                true
            }
        }

        let registry = Arc::new(daemon::ActiveJobRegistry::new());
        let started = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let runner = Arc::new(CancellableSlowRunner {
            started: Arc::clone(&started),
        });

        let bundle = serde_json::json!({
            "entry_file": "src/lib.rs",
            "function": "f",
            "files": {
                "src/lib.rs": "pub fn f(x: u64) -> u64 { x }\n"
            }
        });
        let req = VerifyJobRequest {
            job_id: 555,
            language: VerifyLanguage::Rust,
            target_tier: VerifyTargetTier::L3Contract,
            allow_partial_manual: false,
            timeout_ms: 5_000,
            spec_sha256: [0u8; 32],
            source_bundle_sha256: [0u8; 32],
            function: String::from("f"),
            bundle: serde_json::to_vec(&bundle).unwrap(),
        };
        let req_bytes = req.encode().unwrap();

        let reg_bg = Arc::clone(&registry);
        let run_bg = Arc::clone(&runner);
        let worker = std::thread::spawn(move || {
            daemon::handle_cpw1_frame_with_registry(&req_bytes, run_bg.as_ref(), b"k", &reg_bg)
        });

        for _ in 0..100 {
            if started.load(std::sync::atomic::Ordering::SeqCst) {
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(started.load(std::sync::atomic::Ordering::SeqCst));

        let cancel_frame = CancelVerifyJob { job_id: 555 }.encode();
        let cancel_rep_bytes = daemon::handle_cpw1_frame_with_registry(
            &cancel_frame,
            runner.as_ref(),
            b"k",
            &registry,
        );
        let cancel_rep = VerifyJobReply::decode(&cancel_rep_bytes).unwrap();
        assert_eq!(cancel_rep.verdict, VerifyVerdict::Cancelled);
        assert!(cancel_rep.summary.contains("active"));

        let job_rep_bytes = worker.join().unwrap();
        let job_rep = VerifyJobReply::decode(&job_rep_bytes).unwrap();
        assert_eq!(job_rep.job_id, 555);
        assert_eq!(job_rep.verdict, VerifyVerdict::Cancelled);
    }

    #[test]
    fn verify_cli_manual_fallback_emits_partial_verified_receipt() {
        use cellproof_engine::adapters::AdapterStatus;
        use cellproof_engine::freshness::{load_receipt, verify_receipt_freshness};
        use cellproof_engine::runner::{RunOutcome, RunStatus};
        use std::path::Path;

        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("ffi.rs");
        let spec = tmp.path().join("ffi.spec.toml");
        let residuals = tmp.path().join("residuals.toml");
        let manual_lean = tmp.path().join("ffi.manual.lean");
        let receipt_out = tmp.path().join("ffi.proof.json");

        std::fs::write(&src, "pub fn ffi_addr(p: *const u64) -> u64 { p as u64 }\n").unwrap();
        std::fs::write(
            &spec,
            "target = \"ffi_addr\"\nlanguage = \"rust\"\nfunction = \"ffi_addr\"\nreturn_type = \"u64\"\nrequires = \"x <= 10\"\nensures = \"result == x\"\ntheorem = \"ffi_ok\"\n[params]\nx = \"u64\"\n",
        )
        .unwrap();
        std::fs::write(
            &residuals,
            "[[residual]]\nid = \"R1\"\nfile = \"ffi.rs\"\nline_start = 1\nline_end = 1\nreason = \"raw pointer boundary proved manually\"\napprover = \"maintainer\"\n",
        )
        .unwrap();
        std::fs::write(&manual_lean, "theorem ffi_ok : True := by trivial\n").unwrap();

        // 1) z3 vacuity -> ToolUnavailable (fallback AST)
        // 2) lean --trust=0 driver -> axiom list
        // 3) lean --trust=0 -o olean driver -> Success
        // 4) lean --print-libdir -> libdir path
        // 5) leanchecker -> Success
        let mock = MockRunner::new(
            ["lean", "leanchecker"],
            vec![
                RunOutcome {
                    status: RunStatus::ToolUnavailable,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 0,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("'ffi_ok' depends on axioms: [propext, Quot.sound]\n"),
                    stderr: String::new(),
                    elapsed_ms: 5,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 3,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("/opt/lean/lib\n"),
                    stderr: String::new(),
                    elapsed_ms: 1,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 2,
                },
            ],
        );

        let res = cmd_verify::execute_verify_with_runner(
            &mock,
            &cmd_verify::VerifyCliOpts {
                entry: src,
                spec,
                binary: None,
                residuals: Some(residuals),
                manual_lean: Some(manual_lean),
                lock: None,
                pubkey: None,
                lang: Some(String::from("rust")),
                function: Some(String::from("ffi_addr")),
                runner: String::from("local"),
                strict_spec: false,
                allow_partial: true,
                v4_auto: false,
                out: Some(receipt_out.clone()),
                json: true,
            },
        )
        .unwrap();

        assert_eq!(res.status, AdapterStatus::PartialVerified);
        assert_eq!(res.assurance_level, "PartialVerified");
        assert!(receipt_out.is_file());

        let loaded = load_receipt(&receipt_out).unwrap();
        assert_eq!(loaded.assurance_level, "PartialVerified");
        assert_eq!(loaded.residual_assumptions.len(), 1);
        assert!(verify_receipt_freshness(&loaded, Path::new("."), None, true).is_ok());
        assert_eq!(
            verify_receipt_freshness(&loaded, Path::new("."), None, false)
                .unwrap_err()
                .code,
            "PartialNotAdmitted"
        );
    }

    #[test]
    fn pce_v2_sign_and_verify_bin_detects_single_byte_code_tamper() {
        use cellproof_core::binary::TargetTriple;
        use cellproof_core::vacuity_ast::ContractSpec;
        use cellproof_engine::compiler::{
            build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest,
            CompilerBackend,
        };
        use cellproof_engine::runner::local::LocalSandboxedRunner;
        use cellproof_engine::runner::{CommandRunner, RunnerLimits};

        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("pce_demo.rs");
        let spec = tmp.path().join("pce_demo.spec.toml");
        std::fs::write(
            &src,
            "#[no_mangle]\npub extern \"C\" fn inc_pce(x: u64) -> u64 { x.wrapping_add(1) }\n",
        )
        .unwrap();
        std::fs::write(
            &spec,
            "function = \"inc_pce\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n",
        )
        .unwrap();

        let (report, _rec) = build_and_verify(
            &runner,
            &BuildAndVerifyOpts {
                build: BuildRequest {
                    language: String::from("rust"),
                    entry_path: src,
                    targets: vec![TargetTriple::host_default()],
                    kind: ArtifactKind::SharedLib,
                    mode: BuildMode::FastNative,
                    backend: CompilerBackend::Auto,
                    strict_zero_llvm: false,
                    release: true,
                    out_dir: tmp.path().join("dist"),
                    limits: RunnerLimits::default(),
                },
                contract: Some(ContractSpec {
                    function: String::from("inc_pce"),
                    params: std::collections::BTreeMap::from([(
                        String::from("x"),
                        String::from("u64"),
                    )]),
                    requires_expr: String::from("x <= 1000"),
                    ensures_expr: String::from("result == x + 1"),
                }),
                param_order: vec![String::from("x")],
                return_type: String::from("u64"),
                extra_contracts: Vec::new(),
                spec_path: Some(spec),
                strict_spec: true,
                verify_source: false,
                source_optional: true,
                verify_binary: true,
                embed_cprf: true,
                project_root: tmp.path().to_path_buf(),
            },
        );
        assert!(report.ok, "build_and_verify failed: {:?}", report.errors);
        let bin_path = PathBuf::from(&report.artifacts[0].artifact_path);

        // Create encrypted Ed25519 key + trusted pubkey
        let seed = [0x99u8; 32];
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        let pk = sk.verifying_key().to_bytes();
        let pass = "cellproof-pce-test-pass";
        let env_var = "CELLPROOF_TEST_PCE_PASS_V050";
        std::env::set_var(env_var, pass);
        let key_path = tmp.path().join("pce.key.enc");
        let pub_path = tmp.path().join("maintainer.pub");
        std::fs::write(
            &key_path,
            cmd_lock::encrypt_signing_seed(&seed, &pk, pass).unwrap(),
        )
        .unwrap();
        std::fs::write(
            &pub_path,
            format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
        )
        .unwrap();

        let signed_path = tmp.path().join("inc_pce.signed.so");
        let sign_val = cmd_binary::sign_binary_file(&cmd_binary::SignBinOpts {
            binary: bin_path,
            receipt: None,
            out: Some(signed_path.clone()),
            key: Some(key_path),
            passphrase_env: Some(String::from(env_var)),
            passphrase_stdin: false,
            json: true,
        })
        .unwrap();
        assert_eq!(sign_val["ok"].as_bool(), Some(true));
        assert_eq!(sign_val["format"].as_str(), Some("cprf-v2-signed-pce"));
        assert_eq!(sign_val["assurance_level"].as_str(), Some("V3"));

        // CellOS Loader exec gate & `cellproof receipt` both pass on untampered binary
        let ver_val =
            cmd_binary::verify_binary_pce_file(&signed_path, &pub_path, Some("V3"), false).unwrap();
        assert_eq!(ver_val["pce_v2_verified"].as_bool(), Some(true));

        let rec_val = cmd_receipt::check_receipt_target(
            &signed_path,
            tmp.path(),
            None,
            Some(&pub_path),
            Some("V3"),
            false,
        )
        .unwrap();
        assert_eq!(rec_val["format"].as_str(), Some("cprf-v2-signed-pce"));
        assert_eq!(rec_val["pce_v2_verified"].as_bool(), Some(true));

        // Flip 1 byte in an executable PT_LOAD / .text region and verify fail-closed CodeImageTampered
        let mut tampered = std::fs::read(&signed_path).unwrap();
        let sym = cellproof_core::binary::extract_binary_function(&tampered, "inc_pce").unwrap();
        let pos = tampered
            .windows(sym.bytes.len())
            .position(|w| w == sym.bytes)
            .expect("function bytes located in signed binary");
        tampered[pos] ^= 0x01;
        std::fs::write(&signed_path, &tampered).unwrap();

        let err_verify =
            cmd_binary::verify_binary_pce_file(&signed_path, &pub_path, Some("V3"), false)
                .unwrap_err();
        assert!(
            err_verify.contains("CodeImageTampered"),
            "expected CodeImageTampered, got: {err_verify}"
        );
        let err_receipt = cmd_receipt::check_receipt_target(
            &signed_path,
            tmp.path(),
            None,
            Some(&pub_path),
            Some("V3"),
            false,
        )
        .unwrap_err();
        assert!(
            err_receipt.contains("CodeImageTampered"),
            "expected CodeImageTampered from receipt, got: {err_receipt}"
        );
    }

    #[test]
    fn toolchain_cli_dry_run_and_bundle_install_roundtrip() {
        use cellproof_engine::runner::local::LocalSandboxedRunner;
        use cellproof_engine::toolchain_pack::{
            install_toolchain_pack, pack_toolchain_bundle, ToolchainInstallOpts, ToolchainProfile,
        };

        let tmp = tempfile::tempdir().unwrap();
        let dry_dir = tmp.path().join("dry");
        assert_eq!(
            cmd_toolchain::run_toolchain_install(
                String::from("zero-llvm"),
                true,
                Some(dry_dir.clone()),
                false,
                None,
                None,
                None,
                true,
                true,
            ),
            ExitCode::SUCCESS
        );
        assert!(!dry_dir.exists(), "dry-run must not write files");

        // Pack a portable Zero-LLVM bundle and install it with SHA-256 enforcement
        let runner = LocalSandboxedRunner::new();
        let stage = tmp.path().join("stage");
        std::fs::create_dir_all(stage.join("bin")).unwrap();
        std::fs::write(stage.join("bin/tcc"), "#!/bin/sh\necho tcc-fake\n").unwrap();
        let archive = tmp.path().join("pack.tar.gz");
        let (sha, count) = pack_toolchain_bundle(&stage, &archive, &runner).unwrap();
        assert_eq!(count, 1);

        let dest = tmp.path().join("installed");
        let rep = install_toolchain_pack(
            &ToolchainInstallOpts {
                profile: ToolchainProfile::ZeroLlvm,
                explicit_dir: Some(dest.clone()),
                cellos_system: false,
                bundle: Some(archive.clone()),
                url: None,
                expected_sha256: Some(sha),
                dry_run: false,
            },
            &runner,
        )
        .unwrap();
        assert!(rep.ok);
        assert!(dest.join("bin/tcc").is_file());
        assert!(dest.join("toolchain-pack.toml").is_file());
        assert!(dest.join("env.sh").is_file());
        assert!(dest.join("env.ps1").is_file());

        // Mismatched digest must fail closed
        let bad = install_toolchain_pack(
            &ToolchainInstallOpts {
                profile: ToolchainProfile::ZeroLlvm,
                explicit_dir: Some(tmp.path().join("bad_dest")),
                cellos_system: false,
                bundle: Some(archive),
                url: None,
                expected_sha256: Some("0".repeat(64)),
                dry_run: false,
            },
            &runner,
        )
        .unwrap_err();
        assert!(bad.contains("BundleDigestMismatch"), "got: {bad}");
    }

    #[test]
    fn cegis_diagnose_cli_outputs_structured_repair_packet() {
        use cellproof_engine::cegis::CegisFailureClass;
        use cellproof_engine::runner::local::LocalSandboxedRunner;
        use cellproof_engine::runner::{CommandRunner, CommandSpec, RunStatus, RunnerLimits};

        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("buggy.rs");
        let spec = tmp.path().join("buggy.spec.toml");
        let bin = tmp.path().join("libbuggy.so");
        std::fs::write(
            &src,
            "#[no_mangle]\npub extern \"C\" fn calc_fee(x: u64) -> u64 { if x == 77 { 0 } else { x.wrapping_add(1) } }\n",
        )
        .unwrap();
        std::fs::write(
            &spec,
            "function = \"calc_fee\"\nlanguage = \"rust\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n",
        )
        .unwrap();

        let compile = runner.run(
            &CommandSpec::new(
                "rustc",
                [
                    "--crate-type=cdylib",
                    "-C",
                    "opt-level=2",
                    "-o",
                    &bin.to_string_lossy(),
                    &src.to_string_lossy(),
                ],
            ),
            &RunnerLimits::default(),
        );
        assert_eq!(compile.status, RunStatus::Success, "{}", compile.stderr);

        let packet = cmd_cegis::execute_cegis_diagnose_with_runner(
            &runner,
            &cmd_cegis::CegisDiagnoseCliOpts {
                entry: src,
                spec,
                binary: Some(bin),
                lock: None,
                pubkey: None,
                lang: Some(String::from("rust")),
                function: Some(String::from("calc_fee")),
                strict_spec: true,
                iteration: 1,
                max_iters: 5,
                json: true,
            },
        )
        .unwrap();

        assert_eq!(packet.status, CegisFailureClass::Counterexample);
        assert!(!packet.counterexamples.is_empty());
        assert_eq!(
            packet.counterexamples[0]
                .inputs
                .get("x")
                .map(String::as_str),
            Some("77")
        );
        assert!(!packet.repair_directives.is_empty());
        assert!(!packet.forbidden_mutations.is_empty());
    }

    #[test]
    fn multi_function_spec_verifies_and_embeds_aggregate_cprf_in_binary() {
        use cellproof_core::binary::{extract_binary_proof_note, TargetTriple};
        use cellproof_core::receipt::unpack_elf_note;
        use cellproof_core::vacuity_ast::ContractSpec;
        use cellproof_engine::compiler::{
            build_and_verify, ArtifactKind, BuildAndVerifyOpts, BuildMode, BuildRequest,
            CompilerBackend, FunctionVerifyTarget,
        };
        use cellproof_engine::runner::local::LocalSandboxedRunner;
        use cellproof_engine::runner::{CommandRunner, RunnerLimits};

        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("wallet.rs");
        let spec = tmp.path().join("wallet.spec.toml");
        std::fs::write(
            &src,
            "#[no_mangle]\npub extern \"C\" fn debit(balance: u64, amount: u64) -> u64 { if amount > balance { 0 } else { balance.wrapping_sub(amount) } }\n#[no_mangle]\npub extern \"C\" fn credit(balance: u64, amount: u64) -> u64 { balance.wrapping_add(amount) }\n",
        )
        .unwrap();
        std::fs::write(
            &spec,
            "target = \"wallet\"\nlanguage = \"rust\"\n\n[[functions]]\nfunction = \"debit\"\nreturn_type = \"u64\"\nrequires = \"balance <= 1000 && amount <= 1000\"\nensures = \"((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))\"\n[functions.params]\nbalance = \"u64\"\namount = \"u64\"\n\n[[functions]]\nfunction = \"credit\"\nreturn_type = \"u64\"\nrequires = \"balance <= 1000 && amount <= 1000\"\nensures = \"result == balance + amount\"\n[functions.params]\nbalance = \"u64\"\namount = \"u64\"\n",
        )
        .unwrap();

        let doc = cmd_verify::load_spec_toml(&spec).unwrap();
        let fns = doc.resolved_functions(None).unwrap();
        assert_eq!(fns.len(), 2);
        assert_eq!(fns[0].param_order, vec!["balance", "amount"]);
        assert_eq!(fns[1].param_order, vec!["balance", "amount"]);

        let f0 = &fns[0];
        let f1 = &fns[1];
        let (rep, rec_opt) = build_and_verify(
            &runner,
            &BuildAndVerifyOpts {
                build: BuildRequest {
                    language: String::from("rust"),
                    entry_path: src.clone(),
                    targets: vec![TargetTriple::host_default()],
                    kind: ArtifactKind::SharedLib,
                    mode: BuildMode::FastNative,
                    backend: CompilerBackend::Auto,
                    strict_zero_llvm: false,
                    release: true,
                    out_dir: tmp.path().join("dist"),
                    limits: RunnerLimits::default(),
                },
                contract: Some(ContractSpec {
                    function: f0.function.clone(),
                    params: f0.params.clone(),
                    requires_expr: f0.requires.clone(),
                    ensures_expr: f0.ensures.clone(),
                }),
                param_order: f0.param_order.clone(),
                return_type: f0.return_type.clone(),
                extra_contracts: vec![FunctionVerifyTarget {
                    contract: ContractSpec {
                        function: f1.function.clone(),
                        params: f1.params.clone(),
                        requires_expr: f1.requires.clone(),
                        ensures_expr: f1.ensures.clone(),
                    },
                    param_order: f1.param_order.clone(),
                    return_type: f1.return_type.clone(),
                }],
                spec_path: Some(spec.clone()),
                strict_spec: true,
                verify_source: false,
                source_optional: true,
                verify_binary: true,
                embed_cprf: true,
                project_root: tmp.path().to_path_buf(),
            },
        );
        assert!(rep.ok, "multi-fn build failed: {:?}", rep.errors);
        let rec = rec_opt.expect("receipt emitted");
        assert_eq!(rec.assurance_level, "V3");
        assert!(rec
            .obligations
            .iter()
            .any(|o| o.function == "debit" && o.kind == "binary_equiv"));
        assert!(rec
            .obligations
            .iter()
            .any(|o| o.function == "credit" && o.kind == "binary_equiv"));
        let raw_bin = std::fs::read(&rep.artifacts[0].artifact_path).unwrap();
        let note = extract_binary_proof_note(&raw_bin).expect("CPRF embedded");
        let summary = unpack_elf_note(&note).unwrap();
        assert_eq!(summary.proved_count as usize, rec.proved_count);
        assert!(summary.proved_count >= 4);

        // Introduce a bug into the 2nd function (`credit`) -> must fail closed!
        std::fs::write(
            &src,
            "#[no_mangle]\npub extern \"C\" fn debit(balance: u64, amount: u64) -> u64 { if amount > balance { 0 } else { balance.wrapping_sub(amount) } }\n#[no_mangle]\npub extern \"C\" fn credit(balance: u64, amount: u64) -> u64 { balance.wrapping_add(amount).wrapping_add(1) }\n",
        )
        .unwrap();
        let (bad_rep, _) = build_and_verify(
            &runner,
            &BuildAndVerifyOpts {
                build: BuildRequest {
                    language: String::from("rust"),
                    entry_path: src,
                    targets: vec![TargetTriple::host_default()],
                    kind: ArtifactKind::SharedLib,
                    mode: BuildMode::FastNative,
                    backend: CompilerBackend::Auto,
                    strict_zero_llvm: false,
                    release: true,
                    out_dir: tmp.path().join("dist-bad"),
                    limits: RunnerLimits::default(),
                },
                contract: Some(ContractSpec {
                    function: f0.function.clone(),
                    params: f0.params.clone(),
                    requires_expr: f0.requires.clone(),
                    ensures_expr: f0.ensures.clone(),
                }),
                param_order: f0.param_order.clone(),
                return_type: f0.return_type.clone(),
                extra_contracts: vec![FunctionVerifyTarget {
                    contract: ContractSpec {
                        function: f1.function.clone(),
                        params: f1.params.clone(),
                        requires_expr: f1.requires.clone(),
                        ensures_expr: f1.ensures.clone(),
                    },
                    param_order: f1.param_order.clone(),
                    return_type: f1.return_type.clone(),
                }],
                spec_path: Some(spec),
                strict_spec: true,
                verify_source: false,
                source_optional: true,
                verify_binary: true,
                embed_cprf: true,
                project_root: tmp.path().to_path_buf(),
            },
        );
        assert!(!bad_rep.ok, "bug in 2nd function must fail closed");
    }

    #[test]
    fn check_suite_runs_offline_across_languages_and_hits_incremental_cache() {
        use cellproof_engine::runner::local::LocalSandboxedRunner;
        use cellproof_engine::runner::CommandRunner;

        let runner = LocalSandboxedRunner::new();
        if !runner.tool_available("rustc") {
            return;
        }
        let tmp = tempfile::tempdir().unwrap();
        let src_dir = tmp.path().join("src");
        let spec_dir = tmp.path().join(".agents/specs");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::create_dir_all(&spec_dir).unwrap();

        let py_src = src_dir.join("quota.py");
        std::fs::write(
            &py_src,
            "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    return balance - amount\n",
        )
        .unwrap();
        std::fs::write(
            spec_dir.join("quota.spec.toml"),
            "target = \"quota\"\nlanguage = \"python\"\nfunction = \"debit\"\nreturn_type = \"int\"\nrequires = \"balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000\"\nensures = \"((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))\"\n[params]\nbalance = \"int\"\namount = \"int\"\n",
        )
        .unwrap();

        let rs_src = src_dir.join("math.rs");
        std::fs::write(
            &rs_src,
            "#[no_mangle]\npub extern \"C\" fn inc(x: u64) -> u64 { x.wrapping_add(1) }\n",
        )
        .unwrap();
        std::fs::write(
            spec_dir.join("math.spec.toml"),
            "target = \"math\"\nlanguage = \"rust\"\nfunction = \"inc\"\nreturn_type = \"u64\"\nrequires = \"x <= 1000\"\nensures = \"result == x + 1\"\n[params]\nx = \"u64\"\n",
        )
        .unwrap();

        std::fs::write(
            tmp.path().join("cellproof.toml"),
            "[workspace]\nname = \"suite\"\nrequire = \"V2\"\nstrict_spec = true\n\n[[target]]\nname = \"quota\"\nentry = \"src/quota.py\"\nspec = \".agents/specs/quota.spec.toml\"\nlanguage = \"python\"\n\n[[target]]\nname = \"math\"\nentry = \"src/math.rs\"\nspec = \".agents/specs/math.spec.toml\"\nlanguage = \"rust\"\nbuild = true\nrequire = \"V3\"\n",
        )
        .unwrap();

        let opts = cmd_check::CheckCliOpts {
            manifest: None,
            root: tmp.path().to_path_buf(),
            require: None,
            force: false,
            sign: false,
            key: None,
            passphrase_env: None,
            passphrase_stdin: false,
            allow_partial: false,
            strict_spec: true,
            jobs: Some(2),
            format: String::from("text"),
            watch: false,
            poll_ms: 100,
            max_cycles: None,
            json: true,
        };

        // Pass 1: cold run proves Python at V2 (offline cellproof-source-qfbv) + Rust at V3 (B2)
        let rep1 = cmd_check::execute_check_with_runner(&runner, &opts, None).unwrap();
        assert!(rep1.ok, "pass 1 failed: {:?}", rep1.targets);
        assert_eq!(rep1.total_targets, 2);
        assert_eq!(rep1.cached_targets, 0);
        assert_eq!(rep1.targets[0].assurance_level, "V2");
        assert_eq!(rep1.targets[1].assurance_level, "V3");

        // Pass 2: warm incremental cache hits BOTH targets without re-running solver/compiler
        let rep2 = cmd_check::execute_check_with_runner(&runner, &opts, None).unwrap();
        assert!(rep2.ok);
        assert_eq!(
            rep2.cached_targets, 2,
            "expected 2 cache hits: {:?}",
            rep2.targets
        );

        // Pass 3: mutate 1 line of Python -> invalidates ONLY Python target; Rust stays cached!
        std::fs::write(
            &py_src,
            "def debit(balance: int, amount: int) -> int:\n    if amount >= balance:\n        return 0\n    return balance - amount\n",
        )
        .unwrap();
        let rep3 = cmd_check::execute_check_with_runner(&runner, &opts, None).unwrap();
        assert!(rep3.ok, "pass 3 failed: {:?}", rep3.targets);
        assert_eq!(rep3.cached_targets, 1);
        assert!(
            !rep3.targets[0].cached,
            "modified Python target must re-verify"
        );
        assert!(
            rep3.targets[1].cached,
            "untouched Rust target must hit cache"
        );
    }

    #[test]
    fn infer_spec_mines_verified_multifunction_contracts_and_gate_blocks_protected_out() {
        use cellproof_engine::adapters::AdapterStatus;
        use cellproof_engine::runner::RunnerLimits;
        use cellproof_engine::spec_infer::infer_specs_for_source;

        let tmp = tempfile::tempdir().unwrap();
        let src = tmp.path().join("ops.py");
        std::fs::write(
            &src,
            "def clamp_val(x: int, limit: int) -> int:\n    if x > limit:\n        return limit\n    return x\n\ndef inc(x: int) -> int:\n    return x + 1\n",
        )
        .unwrap();

        // Zero external provers available: infer-spec must still prove V2 offline
        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let rep =
            infer_specs_for_source(&mock, &src, Some("python"), None, &RunnerLimits::default())
                .unwrap();
        assert!(rep.ok, "infer_spec failed: {:?}", rep.functions);
        assert_eq!(rep.functions.len(), 2);
        assert!(rep.functions.iter().all(|f| f.verified_v2));

        let spec_path = tmp.path().join("draft.spec.toml");
        std::fs::write(&spec_path, &rep.rendered_spec_toml).unwrap();
        let parsed = cmd_verify::load_spec_toml(&spec_path)
            .unwrap()
            .resolved_functions(None)
            .unwrap();
        assert_eq!(parsed.len(), 2);

        let verified = cmd_verify::execute_verify_with_runner_in_root(
            &mock,
            &cmd_verify::VerifyCliOpts {
                entry: src,
                spec: spec_path,
                binary: None,
                residuals: None,
                manual_lean: None,
                lock: None,
                pubkey: None,
                lang: Some(String::from("python")),
                function: None,
                runner: String::from("local"),
                strict_spec: true,
                allow_partial: false,
                v4_auto: false,
                out: None,
                json: true,
            },
            tmp.path(),
        )
        .unwrap();
        assert_eq!(verified.status, AdapterStatus::Proved);
        assert_eq!(verified.assurance_level, "V2");

        // Spec-Guard MUST block AI from invoking `cellproof infer-spec --out .agents/specs/...`
        assert!(cmd_gate::evaluate_pre_tool_payload(
            r#"{"tool_name":"Bash","tool_input":{"command":"cellproof infer-spec src/ops.py --out .agents/specs/ops.spec.toml"}}"#
        )
        .is_err());
        // Read-only `infer-spec --json` to stdout is allowed
        assert!(cmd_gate::evaluate_pre_tool_payload(
            r#"{"tool_name":"Bash","tool_input":{"command":"cellproof infer-spec src/ops.py --json"}}"#
        )
        .is_ok());
    }

    #[test]
    fn daemon_verify_job_verifies_multifunction_spec_over_cpw1() {
        use cellproof_core::receipt::{hex_decode_exact, sha256_hex};
        use cellproof_core::wire::AssuranceLevelWire;

        let spec_body = "target = \"ops\"\nlanguage = \"python\"\n\n[[functions]]\nfunction = \"debit\"\nreturn_type = \"int\"\nrequires = \"balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000\"\nensures = \"((amount > balance) ==> (result == 0)) && ((amount <= balance) ==> (result == balance - amount))\"\n[functions.params]\nbalance = \"int\"\namount = \"int\"\n\n[[functions]]\nfunction = \"credit\"\nreturn_type = \"int\"\nrequires = \"balance >= 0 && balance <= 1000 && amount >= 0 && amount <= 1000\"\nensures = \"result == balance + amount\"\n[functions.params]\nbalance = \"int\"\namount = \"int\"\n";
        let spec_digest: [u8; 32] = hex_decode_exact(&sha256_hex(spec_body.as_bytes())).unwrap();

        let good_bundle = serde_json::json!({
            "entry_file": "src/ops.py",
            "spec_file": "ops.spec.toml",
            "files": {
                "src/ops.py": "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    return balance - amount\n\ndef credit(balance: int, amount: int) -> int:\n    return balance + amount\n",
                "ops.spec.toml": spec_body,
            }
        });
        let req = VerifyJobRequest {
            job_id: 701,
            language: VerifyLanguage::Python,
            target_tier: VerifyTargetTier::L3Contract,
            allow_partial_manual: false,
            timeout_ms: 5000,
            spec_sha256: spec_digest,
            source_bundle_sha256: [0u8; 32],
            function: String::from("*"),
            bundle: serde_json::to_vec(&good_bundle).unwrap(),
        };
        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let rep_bytes =
            daemon::handle_cpw1_frame(&req.encode().unwrap(), &mock, b"test-worker-key");
        let rep = VerifyJobReply::decode(&rep_bytes).unwrap();
        assert_eq!(
            rep.verdict,
            VerifyVerdict::Proved,
            "summary: {}",
            rep.summary
        );
        assert_eq!(rep.assurance, AssuranceLevelWire::V2);
        assert!(
            rep.proved_count >= 4,
            "expected >= 4 proved obligations across 2 functions, got {}",
            rep.proved_count
        );

        // Mutate the 2nd function (`credit`) -> CPW1 daemon MUST return Counterexample
        let bad_bundle = serde_json::json!({
            "entry_file": "src/ops.py",
            "spec_file": "ops.spec.toml",
            "files": {
                "src/ops.py": "def debit(balance: int, amount: int) -> int:\n    if amount > balance:\n        return 0\n    return balance - amount\n\ndef credit(balance: int, amount: int) -> int:\n    return balance + amount + 1\n",
                "ops.spec.toml": spec_body,
            }
        });
        let bad_req = VerifyJobRequest {
            job_id: 702,
            language: VerifyLanguage::Python,
            target_tier: VerifyTargetTier::L3Contract,
            allow_partial_manual: false,
            timeout_ms: 5000,
            spec_sha256: spec_digest,
            source_bundle_sha256: [0u8; 32],
            function: String::from("*"),
            bundle: serde_json::to_vec(&bad_bundle).unwrap(),
        };
        let bad_bytes =
            daemon::handle_cpw1_frame(&bad_req.encode().unwrap(), &mock, b"test-worker-key");
        let bad_rep = VerifyJobReply::decode(&bad_bytes).unwrap();
        assert_eq!(
            bad_rep.verdict,
            VerifyVerdict::Counterexample,
            "expected Counterexample on mutated 2nd function, got {:?} ({})",
            bad_rep.verdict,
            bad_rep.summary
        );
    }

    fn copy_dir_recursive(src: &std::path::Path, dst: &std::path::Path) {
        std::fs::create_dir_all(dst).unwrap();
        for entry in std::fs::read_dir(src).unwrap().flatten() {
            let sp = entry.path();
            let dp = dst.join(entry.file_name());
            if sp.is_dir() {
                copy_dir_recursive(&sp, &dp);
            } else {
                std::fs::copy(&sp, &dp).unwrap();
            }
        }
    }

    #[test]
    fn cellos_reference_suite_verifies_in_parallel_emits_sarif_junit_and_passes_stop_gate() {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let ref_src = manifest_dir
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("examples/cellos-reference");
        assert!(
            ref_src.join("cellproof.toml").is_file(),
            "missing examples/cellos-reference at {}",
            ref_src.display()
        );

        let tmp = tempfile::tempdir().unwrap();
        copy_dir_recursive(&ref_src, tmp.path());

        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let opts = cmd_check::CheckCliOpts {
            manifest: None,
            root: tmp.path().to_path_buf(),
            require: None,
            force: false,
            sign: false,
            key: None,
            passphrase_env: None,
            passphrase_stdin: false,
            allow_partial: false,
            strict_spec: true,
            jobs: Some(4),
            format: String::from("sarif"),
            watch: false,
            poll_ms: 50,
            max_cycles: Some(1),
            json: false,
        };

        let rep = cmd_check::execute_check_with_runner(&mock, &opts, None).unwrap();
        assert!(rep.ok, "cellos-reference failed: {:?}", rep.targets);
        assert_eq!(rep.total_targets, 4);
        assert_eq!(rep.proved_targets, 4);
        assert_eq!(rep.failed_targets, 0);
        // Verify deterministic target ordering preserved under parallel `-j 4`
        let names: Vec<&str> = rep.targets.iter().map(|t| t.name.as_str()).collect();
        assert_eq!(
            names,
            vec!["cspace", "charge_journal", "frame_guard", "policy_monty"]
        );

        // SARIF 2.1.0 & JUnit XML renderers
        let sarif_json: serde_json::Value =
            serde_json::from_str(&cmd_check::render_check_sarif(&rep)).unwrap();
        assert_eq!(sarif_json["version"].as_str(), Some("2.1.0"));
        assert_eq!(
            sarif_json["runs"][0]["results"].as_array().unwrap().len(),
            4
        );

        let junit = cmd_check::render_check_junit(&rep);
        assert!(junit.contains("<testsuites tests=\"4\" failures=\"0\""));
        assert!(junit.contains("classname=\"cellproof.rust\" name=\"cspace\""));

        // Hardened Stop Gate & Pre-Commit Gate cover all 4 Ed25519-signed locked specs!
        let stop_ok = cmd_gate::evaluate_stop_gate(tmp.path(), None, None, None, "V2").unwrap();
        assert!(
            stop_ok.contains("covering all 4 locked spec(s)"),
            "{stop_ok}"
        );
        let pc_ok = cmd_gate::evaluate_pre_commit_gate(tmp.path(), "V2").unwrap();
        assert!(pc_ok.contains("covering all 4 locked spec(s)"), "{pc_ok}");

        // Watch fingerprint detects source modification
        let fp1 = cmd_check::compute_workspace_watch_fingerprint(tmp.path(), None);
        std::fs::write(
            tmp.path().join("src/policy_monty.py"),
            "def allow_tool_call(tier: int, risk: int) -> bool:\n    return False\n",
        )
        .unwrap();
        let fp2 = cmd_check::compute_workspace_watch_fingerprint(tmp.path(), None);
        assert_ne!(fp1, fp2);
    }

    #[test]
    fn verify_cli_v4_auto_emits_foundational_v4_receipt_without_manual_lean_files() {
        use cellproof_engine::adapters::AdapterStatus;
        use cellproof_engine::runner::{RunOutcome, RunStatus};

        let tmp = tempfile::tempdir().unwrap();
        let elf_path = tmp.path().join("attenuate.elf");
        let spec_path = tmp.path().join("attenuate.spec.toml");
        let rec_out = tmp.path().join("attenuate.proof.json");

        // Minimal ELF64 LE x86-64 binary with `attenuate_rights_mask`
        let code: &[u8] = &[
            0x48, 0x89, 0xf0, 0x48, 0xf7, 0xd7, 0x48, 0x85, 0xfe, 0xb9, 0x00, 0x00, 0x00, 0x00,
            0x48, 0x0f, 0x45, 0xc1, 0xc3,
        ];
        let mut buf = vec![0u8; 64];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2;
        buf[5] = 1;
        buf[6] = 1;
        buf[16..18].copy_from_slice(&3u16.to_le_bytes());
        buf[18..20].copy_from_slice(&62u16.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&5u16.to_le_bytes());
        buf[62..64].copy_from_slice(&4u16.to_le_bytes());
        let text_off = buf.len();
        buf.extend_from_slice(code);
        let mut strtab = vec![0u8];
        let n_idx = strtab.len() as u32;
        strtab.extend_from_slice(b"attenuate_rights_mask\0");
        let str_off = buf.len();
        buf.extend_from_slice(&strtab);
        let mut symtab = vec![0u8; 24];
        let mut s = [0u8; 24];
        s[0..4].copy_from_slice(&n_idx.to_le_bytes());
        s[4] = 0x12;
        s[6..8].copy_from_slice(&1u16.to_le_bytes());
        s[8..16].copy_from_slice(&0x1000u64.to_le_bytes());
        s[16..24].copy_from_slice(&(code.len() as u64).to_le_bytes());
        symtab.extend_from_slice(&s);
        let sym_off = buf.len();
        buf.extend_from_slice(&symtab);
        let mut shstr = vec![0u8];
        let nt = shstr.len() as u32;
        shstr.extend_from_slice(b".text\0");
        let ns = shstr.len() as u32;
        shstr.extend_from_slice(b".symtab\0");
        let nst = shstr.len() as u32;
        shstr.extend_from_slice(b".strtab\0");
        let nsh = shstr.len() as u32;
        shstr.extend_from_slice(b".shstrtab\0");
        let shstr_off = buf.len();
        buf.extend_from_slice(&shstr);
        let shoff = buf.len();
        buf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        let mk_sh = |nm: u32, ty: u32, fl: u64, ad: u64, of: usize, sz: usize, lk: u32, es: u64| {
            let mut h = [0u8; 64];
            h[0..4].copy_from_slice(&nm.to_le_bytes());
            h[4..8].copy_from_slice(&ty.to_le_bytes());
            h[8..16].copy_from_slice(&fl.to_le_bytes());
            h[16..24].copy_from_slice(&ad.to_le_bytes());
            h[24..32].copy_from_slice(&(of as u64).to_le_bytes());
            h[32..40].copy_from_slice(&(sz as u64).to_le_bytes());
            h[40..44].copy_from_slice(&lk.to_le_bytes());
            h[56..64].copy_from_slice(&es.to_le_bytes());
            h
        };
        buf.extend_from_slice(&[0u8; 64]);
        buf.extend_from_slice(&mk_sh(nt, 1, 0x6, 0x1000, text_off, code.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(ns, 2, 0, 0, sym_off, symtab.len(), 3, 24));
        buf.extend_from_slice(&mk_sh(nst, 3, 0, 0, str_off, strtab.len(), 0, 0));
        buf.extend_from_slice(&mk_sh(nsh, 3, 0, 0, shstr_off, shstr.len(), 0, 0));
        std::fs::write(&elf_path, &buf).unwrap();

        std::fs::write(
            &spec_path,
            "target = \"attenuate\"\nfunction = \"attenuate_rights_mask\"\nreturn_type = \"u64\"\nrequires = \"parent <= 255 && req <= 255\"\nensures = \"((req & (~parent)) != 0 ==> result == 0) && ((req & (~parent)) == 0 ==> result == req)\"\n[params]\nparent = \"u64\"\nreq = \"u64\"\n",
        )
        .unwrap();

        let mock = MockRunner::new(
            ["lean", "leanchecker"],
            vec![
                RunOutcome {
                    status: RunStatus::ToolUnavailable,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 0,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from(
                        "'attenuate_rights_mask_v4_auto' depends on axioms: [propext, Lean.ofReduceBool, Lean.trustCompiler, Quot.sound]\n",
                    ),
                    stderr: String::new(),
                    elapsed_ms: 8,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 3,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::from("/opt/lean/lib\n"),
                    stderr: String::new(),
                    elapsed_ms: 1,
                },
                RunOutcome {
                    status: RunStatus::Success,
                    stdout: String::new(),
                    stderr: String::new(),
                    elapsed_ms: 2,
                },
            ],
        );

        let res = cmd_verify::execute_verify_with_runner_in_root(
            &mock,
            &cmd_verify::VerifyCliOpts {
                entry: elf_path,
                spec: spec_path,
                binary: None,
                residuals: None,
                manual_lean: None,
                lock: None,
                pubkey: None,
                lang: None,
                function: None,
                runner: String::from("local"),
                strict_spec: true,
                allow_partial: false,
                v4_auto: true,
                out: Some(rec_out.clone()),
                json: true,
            },
            tmp.path(),
        )
        .unwrap();
        assert_eq!(res.status, AdapterStatus::Proved, "raw={}", res.raw_output);
        assert_eq!(res.assurance_level, "V4");
        assert!(rec_out.is_file());
        let loaded = cellproof_engine::freshness::load_receipt(&rec_out).unwrap();
        assert_eq!(loaded.assurance_level, "V4");
        assert_eq!(loaded.language, "lean4");
    }

    #[test]
    fn cpw1_client_enforces_full_payload_hmac_bundle_digest_and_strict_spec() {
        use cellproof_core::receipt::{hex_decode_exact, sha256_hex};
        use cellproof_core::wire::AssuranceLevelWire;
        use cellproof_engine::runner::daemon_client::Cpw1Client;

        let spec_body = "target = \"m\"\nlanguage = \"python\"\nfunction = \"inc\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 100\"\nensures = \"result == x + 1\"\n[params]\nx = \"int\"\n";
        let spec_sha: [u8; 32] = hex_decode_exact(&sha256_hex(spec_body.as_bytes())).unwrap();
        let bundle = serde_json::json!({
            "entry_file": "src/m.py",
            "spec_file": "m.spec.toml",
            "strict_spec": true,
            "files": {
                "src/m.py": "def inc(x: int) -> int:\n    return x + 1\n",
                "m.spec.toml": spec_body,
            }
        });
        let bundle_bytes = serde_json::to_vec(&bundle).unwrap();
        let bundle_sha: [u8; 32] = hex_decode_exact(&sha256_hex(&bundle_bytes)).unwrap();

        let worker_key = b"cpw1-v011-hmac-key";
        let watch = tempfile::tempdir().unwrap();
        let req = VerifyJobRequest {
            job_id: 901,
            language: VerifyLanguage::Python,
            target_tier: VerifyTargetTier::L3Contract,
            allow_partial_manual: false,
            timeout_ms: 5000,
            spec_sha256: spec_sha,
            source_bundle_sha256: bundle_sha,
            function: String::from("inc"),
            bundle: bundle_bytes.clone(),
        };

        // 1. Valid worker key succeeds over watch-dir Cpw1Client
        let watch_bg = watch.path().to_path_buf();
        let bg = std::thread::spawn(move || {
            let mock = MockRunner::new(Vec::<String>::new(), vec![]);
            for _ in 0..80 {
                if daemon::process_watch_dir_once(&watch_bg, &mock, worker_key).unwrap_or(0) > 0 {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
        });
        let client_ok = Cpw1Client::watch_dir(watch.path().to_path_buf())
            .with_worker_key(worker_key.to_vec())
            .with_timeout_ms(5000);
        let rep = client_ok.submit_verify(&req).unwrap();
        bg.join().unwrap();
        assert_eq!(rep.verdict, VerifyVerdict::Proved);
        assert_eq!(rep.assurance, AssuranceLevelWire::V2);
        assert!(rep.verify_worker_hmac(worker_key));

        // 2. Tampering `assurance` (V2 -> V4) in the reply frame is rejected by Cpw1Client!
        let watch_tamper = tempfile::tempdir().unwrap();
        let mut tampered_rep = rep.clone();
        tampered_rep.assurance = AssuranceLevelWire::V4;
        let tampered_bytes = tampered_rep.encode().unwrap();
        let watch_tamper_bg = watch_tamper.path().to_path_buf();
        let bg2 = std::thread::spawn(move || {
            let req_path = watch_tamper_bg.join("job_901.req.cpw1");
            for _ in 0..80 {
                if req_path.is_file() {
                    std::fs::write(watch_tamper_bg.join("job_901.rep.cpw1"), &tampered_bytes)
                        .unwrap();
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
        });
        let client_tamper = Cpw1Client::watch_dir(watch_tamper.path().to_path_buf())
            .with_worker_key(worker_key.to_vec())
            .with_timeout_ms(5000);
        let err = client_tamper.submit_verify(&req).unwrap_err();
        bg2.join().unwrap();
        assert!(
            err.contains("InvalidWorkerSignature"),
            "expected InvalidWorkerSignature, got: {err}"
        );

        // 3. Wrong worker_key is rejected
        let watch_wrong = tempfile::tempdir().unwrap();
        let watch_wrong_bg = watch_wrong.path().to_path_buf();
        let bg3 = std::thread::spawn(move || {
            let mock = MockRunner::new(Vec::<String>::new(), vec![]);
            for _ in 0..80 {
                if daemon::process_watch_dir_once(&watch_wrong_bg, &mock, worker_key).unwrap_or(0)
                    > 0
                {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(10));
            }
        });
        let client_wrong = Cpw1Client::watch_dir(watch_wrong.path().to_path_buf())
            .with_worker_key(b"wrong-key".to_vec())
            .with_timeout_ms(5000);
        let err_wrong = client_wrong.submit_verify(&req).unwrap_err();
        bg3.join().unwrap();
        assert!(err_wrong.contains("InvalidWorkerSignature"));

        // 4. Mismatched `source_bundle_sha256` fails closed with SecurityRefused
        let mut bad_bundle_req = req.clone();
        bad_bundle_req.job_id = 902;
        bad_bundle_req.source_bundle_sha256[0] ^= 0xff;
        let mock = MockRunner::new(Vec::<String>::new(), vec![]);
        let bad_b_rep_bytes =
            daemon::handle_cpw1_frame(&bad_bundle_req.encode().unwrap(), &mock, worker_key);
        let bad_b_rep = VerifyJobReply::decode(&bad_b_rep_bytes).unwrap();
        assert_eq!(bad_b_rep.verdict, VerifyVerdict::SecurityRefused);
        assert!(bad_b_rep.verify_worker_hmac(worker_key));

        // 5. `"strict_spec": true` in bundle rejects trivial WeakSpec (`ensures = "true"`)
        let weak_spec = "target = \"w\"\nlanguage = \"python\"\nfunction = \"inc\"\nreturn_type = \"int\"\nrequires = \"x >= 0 && x <= 10\"\nensures = \"true\"\n[params]\nx = \"int\"\n";
        let weak_sha: [u8; 32] = hex_decode_exact(&sha256_hex(weak_spec.as_bytes())).unwrap();
        let weak_bundle = serde_json::json!({
            "entry_file": "src/m.py",
            "spec_file": "w.spec.toml",
            "strict_spec": true,
            "files": {
                "src/m.py": "def inc(x: int) -> int:\n    return x + 1\n",
                "w.spec.toml": weak_spec,
            }
        });
        let weak_req = VerifyJobRequest {
            job_id: 903,
            language: VerifyLanguage::Python,
            target_tier: VerifyTargetTier::L3Contract,
            allow_partial_manual: false,
            timeout_ms: 5000,
            spec_sha256: weak_sha,
            source_bundle_sha256: [0u8; 32],
            function: String::from("inc"),
            bundle: serde_json::to_vec(&weak_bundle).unwrap(),
        };
        let weak_rep_bytes =
            daemon::handle_cpw1_frame(&weak_req.encode().unwrap(), &mock, worker_key);
        let weak_rep = VerifyJobReply::decode(&weak_rep_bytes).unwrap();
        assert_eq!(weak_rep.verdict, VerifyVerdict::VacuousSpec);
        assert!(weak_rep.verify_worker_hmac(worker_key));
    }

    #[test]
    fn receipt_with_lock_rejects_unpinned_json_receipt_and_stale_pce_binary() {
        use cellproof_core::binary::embed_binary_proof_note;
        use cellproof_core::pce::sign_binary_pce_v2;
        use cellproof_core::receipt::unpack_elf_note;

        let tmp = tempfile::tempdir().unwrap();
        let specs = tmp.path().join(".agents/specs");
        let cfg = tmp.path().join(".cellproof");
        let src_dir = tmp.path().join("src");
        std::fs::create_dir_all(&specs).unwrap();
        std::fs::create_dir_all(&cfg).unwrap();
        std::fs::create_dir_all(&src_dir).unwrap();

        let src_ok = src_dir.join("ok.py");
        let src_unpinned = src_dir.join("rogue.py");
        std::fs::write(&src_ok, "def ok(x: int) -> int:\n    return x + 1\n").unwrap();
        std::fs::write(&src_unpinned, "def rogue(x: int) -> int:\n    return x\n").unwrap();

        let spec_ok = specs.join("ok.spec.toml");
        let spec_unpinned = specs.join("rogue.spec.toml");
        std::fs::write(&spec_ok, "function = \"ok\"\n").unwrap();
        std::fs::write(&spec_unpinned, "function = \"rogue\"\n").unwrap();

        let seed = [0x55u8; 32];
        let sk = ed25519_dalek::SigningKey::from_bytes(&seed);
        let pk = sk.verifying_key().to_bytes();
        let pub_path = cfg.join("maintainer.pub");
        let lock_path = specs.join("spec.lock");
        std::fs::write(
            &pub_path,
            format!("{}\n", cellproof_core::receipt::hex_encode(&pk)),
        )
        .unwrap();

        let lock_v1 = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
            std::collections::BTreeMap::from([(
                String::from(".agents/specs/ok.spec.toml"),
                sha256_file(&spec_ok).unwrap(),
            )]),
            &sk,
        );
        std::fs::write(&lock_path, lock_v1.format()).unwrap();

        let mk_receipt =
            |src: &std::path::Path, spec: &std::path::Path, spec_rel: &str, name: &str| {
                let (file_map, closure) = compute_closure_digest(tmp.path(), &[src]).unwrap();
                ProofReceipt {
                    anticheat_passed: true,
                    artifact_path: None,
                    artifact_sha256: None,
                    assurance_level: String::from("V3"),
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
                            obligation_id: format!("{name}::c"),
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
                    verifier_version: String::from("0.11.0"),
                }
            };

        let rec_ok = mk_receipt(&src_ok, &spec_ok, ".agents/specs/ok.spec.toml", "ok");
        let rec_ok_path = tmp.path().join("ok.proof.json");
        std::fs::write(&rec_ok_path, rec_ok.to_pretty_json().unwrap()).unwrap();

        let rec_rogue = mk_receipt(
            &src_unpinned,
            &spec_unpinned,
            ".agents/specs/rogue.spec.toml",
            "rogue",
        );
        let rec_rogue_path = tmp.path().join("rogue.proof.json");
        std::fs::write(&rec_rogue_path, rec_rogue.to_pretty_json().unwrap()).unwrap();

        // 1. Pinned JSON receipt passes; unpinned JSON receipt fails with UnpinnedSpec
        let ok_res = cmd_receipt::check_receipt_target(
            &rec_ok_path,
            tmp.path(),
            Some(&lock_path),
            Some(&pub_path),
            Some("V2"),
            false,
        );
        assert!(ok_res.is_ok(), "unexpected error: {ok_res:?}");
        let err_json = cmd_receipt::check_receipt_target(
            &rec_rogue_path,
            tmp.path(),
            Some(&lock_path),
            Some(&pub_path),
            Some("V2"),
            false,
        )
        .unwrap_err();
        assert!(
            err_json.contains("UnpinnedSpec"),
            "expected UnpinnedSpec for unlocked JSON receipt, got: {err_json}"
        );

        // 2. Signed CPRF v2 PCE binary passes against lock_v1, then FAILS with UnpinnedSpec once spec.lock rotates!
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&3u16.to_le_bytes());
        elf[18..20].copy_from_slice(&62u16.to_le_bytes());
        let note_v1 = rec_ok.pack_elf_note().unwrap();
        let elf_v1 = embed_binary_proof_note(&elf, &note_v1).unwrap();
        let summary = unpack_elf_note(&note_v1).unwrap();
        let elf_v2 = sign_binary_pce_v2(&elf_v1, &summary, &sk).unwrap();
        let bin_path = tmp.path().join("ok.elf");
        std::fs::write(&bin_path, &elf_v2).unwrap();

        assert!(cmd_receipt::check_receipt_target(
            &bin_path,
            tmp.path(),
            Some(&lock_path),
            Some(&pub_path),
            Some("V3"),
            false,
        )
        .is_ok());

        // Rotate spec & re-sign spec.lock -> old signed PCE binary MUST now fail with UnpinnedSpec!
        std::fs::write(&spec_ok, "function = \"ok\"\n# rotated spec v2\n").unwrap();
        let lock_v2 = cellproof_core::spec_guard::SignedSpecLock::sign_ed25519(
            std::collections::BTreeMap::from([(
                String::from(".agents/specs/ok.spec.toml"),
                sha256_file(&spec_ok).unwrap(),
            )]),
            &sk,
        );
        std::fs::write(&lock_path, lock_v2.format()).unwrap();

        let err_pce = cmd_receipt::check_receipt_target(
            &bin_path,
            tmp.path(),
            Some(&lock_path),
            Some(&pub_path),
            Some("V3"),
            false,
        )
        .unwrap_err();
        assert!(
            err_pce.contains("UnpinnedSpec"),
            "expected UnpinnedSpec for rotated PCE binary, got: {err_pce}"
        );
    }
}
