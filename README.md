# CellProof — 3-Tier Pure Safe-Rust Formal Verification, Binary Audit & Cross-Compilation Suite

CellProof is a standalone, zero-C-FFI (`#![forbid(unsafe_code)]`) formal verification library, multi-format binary verifier, and hybrid cross-platform compiler orchestrator built for **CellOS**, **Haily Desktop**, **Omy**, and **universal AI coding agents** (Claude Code, OpenCode, Cursor, Codex, Antigravity).

See [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) for the canonical `v0.25.0` architecture reference, [docs/SPECIFICATION_V1.md](docs/SPECIFICATION_V1.md) for frozen format/semantics specs, and [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md) for security boundaries.

---

## 3-Tier Architecture

| Tier | Crate | Environment | Purpose |
|---|---|---|---|
| **Tier 1** | `cellproof-core` | `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `default = []` (**0 external deps**) | `CPW1` binary wire codec (verify + cross-build jobs), multi-language line-preserving lexer + Anti-Cheat, `< 1 ms` Verifiable Subset preflight, AST Non-Vacuity & `WeakSpec`, independent RUP UNSAT proof verifier, **multi-format binary parser + DWARF `.debug_line` mapper** (`ELF64`, `PE32+`, `Mach-O 64` + Universal/Fat, `x86_64`/`aarch64`/`riscv64`, hardening audit & cross-format `CPRF` v1/v2 PCE codec), and configurable `SpecRoot` + `SignedSpecLock`. |
| **Tier 2** | `cellproof-engine` | `std`, Pure Safe Rust, Linux / macOS / Windows / CellOS userspace, **0 static C/C++ FFI** | Cross-platform `CommandRunner` (`LocalSandboxedRunner`, path-mapped `WslRunner`, workspace-mounted `ContainerRunner`, `Cpw1Client` daemon offload), structured-TOML `RT-03` `bundle_guard`, SMT-LIB2 `z3 -in` + built-in `cellproof-qfbv-cdcl+rup` Non-Vacuity & `WeakSpec` Gate, modular inter-procedural call summaries, **Multi-Layer Binary Verifier (`B1` + `B2` SMT `QF_BV` + Multi-Format `V4` Lean 4)**, and **Hybrid Cross-Platform Compiler (`CrossCompiler`)**. |
| **Tier 3** | `cellproof-cli` | Standalone static binary (`cellproof`) | CLI-first workflow (`init`, `keygen`, `lock-spec --sign`, `verify-lock`, `revoke-key`, `scan`, **`hunt`**, **`fuzz`**, `verify [--binary]`, `build [--all-platforms]`, `check [--changed] [--cache-dir]`, `doctor`, `cegis`, `inspect-bin`, `sign-bin`, `verify-bin`, `explain-spec`, `receipt`, **`sandbox`**, **`lsp`**), Rust `CPW1` worker `daemon` (TCP + VirtIO `--watch-dir`), **Rust-native cross-platform `gate`** (`pre-tool`, `stop`, `pre-commit`), **Universal `agent install`**, and optional host-pinned MCP (`--features mcp`). |

---

## Supported Languages & Binary Verification Matrix

| Language | Source Verification | Cross-Compile (Win / Linux / macOS / CellOS) | Binary Verification (`B1` + `B2` + `V4`) | Max Assurance |
|---|---|---|---|---|
| **Rust** | Verus + Z3, Kani | `rustc` / `cargo` + Zig cross-linker | PE32+ / ELF64 / Mach-O 64 + `CPRF` | `V2` / `V3` / `V4` |
| **Zig** | Zig typecheck + Zean / Lean 4 `bv_decide` | `zig build-exe` / `zig build-lib` (`-OReleaseSafe`) | PE32+ / ELF64 / Mach-O 64 + `CPRF` | `V3` / `V4` |
| **C** | CN (Cerberus) + ESBMC v8.9 | `zig cc` (host fallback `clang`/`gcc`) | PE32+ / ELF64 / Mach-O 64 + `CPRF` | `V2` / `V3` / `V4` |
| **C++** | ESBMC v8.9 (`--std c++17`) + `clang++ -E` | `zig c++` (host fallback `clang++`/`g++`) | PE32+ / ELF64 / Mach-O 64 + `CPRF` | `V2` / `V3` / `V4` |
| **Python (Monty)** | 100% type-annotated pure functions + CrossHair (Z3) | Source-only (refused for binary build) | Source-only (refused for binary check) | `V2` |
| **TypeScript (`ts_pure`, optional)** | Integer-only `bigint`/`boolean`/`SafeInt53` + SMT `z3` | Source-only | Source-only | `V2` |

### Multi-Layer Binary Verification (`B1` + `B2` + `V4`)
- **Layer B1 (`cellproof inspect-bin`, `< 5 ms`, 0 external deps):** Pure Safe-Rust parser inspecting **ELF64** (Linux/CellOS), **PE32+** (Windows `.exe`/`.dll`, including `DataDirectory[1]` IAT import-table auditing on stripped binaries), and **Mach-O 64** (macOS `x86_64`/`arm64` + Universal Fat) headers, symbol demangling (C, Rust legacy + RFC 2603 v0 `_R...`, C++ Itanium/MSVC, Zig), ELF64 GOT / PE32+ IAT target resolution, security hardening (`NX`/`DEP`, `PIE`/`ASLR`, `RELRO`/`CFG`, banned unsafe imports), and embedded 64-byte `CPRF` proof notes.
- **Layer B2 & Zero-Spec Binary Bug Hunter (`cellproof hunt <binary>`, `cellproof inspect-bin <binary> --hunt` — Zero-Z3 Built-in `V3`):** Pure Safe-Rust `x86_64` (`SysVAmd64` & `Win64` with 32-byte shadow space & stack params), `aarch64` (`Aapcs64` with `UBFM`/`SBFM`/`MADD`/`MSUB`/`TBZ`), and **`riscv64` (`RV64IMAC` + 16-bit `RVC`, `MULH*`, `Riscv64Lp64`)** ISA lifters with hash-consed `SymDag`, **PIC switch jump tables + local `.rodata` windowing**, **per-site `BinaryTrapSite` & panic/GOT/PLT interception**, **bounded loop unrolling (`MAX_LOOP_UNROLL = 16`) with sound unwinding assertions**, **intra-binary `CALL`/`BL`/`JAL` inlining**, and **symbolic stack/array memory (`QF_ABV`)**. Solves via `z3 -in` when installed, or **built-in Pure-Rust `cellproof-qfbv-cdcl+rup`** (`V3` `binary_equiv` and zero-spec machine-code bug hunting with DWARF `.debug_line` attribution and zero external Z3 binary required!).
- **Layer V4 (Foundational Kernel Replay):** Lean 4 `CellProofX86` (`lean --trust=0` + `#print axioms` + `leanchecker`) extracting x86-64 machine code from ELF64, PE32+, or Mach-O 64 binaries.

---

## Dual-Mode Cross-Platform Compilation (`fast-native` Zero-LLVM vs `max-opt` LLVM/Tier-3)

CellProof separates fast, LLVM-free Tier-2 native builds from max-optimization LLVM release builds — and protects **both** with `B1 + B2` binary translation validation:

- **`--mode fast-native` (Zero-LLVM, CellOS Tier-2 Ready):** Uses `zig -fno-llvm` (self-hosted ELF/Mach-O linkers), `rustc-clif`/`cargo-clif` (Pure-Rust Cranelift + `wild`/`zig-ld`), `tcc` (`x86_64-win32-tcc`), and `cproc`+`qbe` (see [docker/Dockerfile.zero-llvm](docker/Dockerfile.zero-llvm)). Add `--strict-zero-llvm` to forbid any LLVM fallback.
- **`--mode max-opt` (Max-Optimization Release / Tier-3 `CPW1`):** Uses full LLVM `-O2`/`-O3`/`-OReleaseSafe` and full C++17 locally or auto-offloaded over `CPW1` to `cellproof daemon` (see [docker/Dockerfile.toolchains](docker/Dockerfile.toolchains)).

```bash
# Fast/Native Zero-LLVM build + B1/B2 binary translation validation + CPRF embedding
cellproof build src/math.c --mode fast-native --strict-zero-llvm --spec .agents/specs/math.spec.toml --json

# Max-Optimization cross-platform matrix (Windows + Linux + macOS) in one command
cellproof build src/lib.rs --mode max-opt --all-platforms --spec .agents/specs/math.spec.toml --json

# Minimal CellOS Tier-2 offload over CPW1 (VirtIO watch-dir or TCP daemon)
cellproof build src/app.cpp --mode max-opt --target windows-x64 --runner daemon --watch-dir /var/run/cellproof --json

# Inspect Zero-LLVM Tier-2 & LLVM compiler/verifier readiness
cellproof toolchain status
```

---

## Universal OS & AI Agent Integration (`CellOS`, `Haily`, `Omy`, `Claude`, `OpenCode`, `Cursor`, `Codex`, `Antigravity`)

Install cross-platform skills and **Rust-native** Spec-Guard / Stop / Git gates (zero `bash` or `python3` hook dependency on Windows & CellOS):

```bash
cellproof agent list
cellproof agent install --target all
# Or target individually: --target cellos,haily,omy,claude
```

- **CellOS:** Embeds `cellproof-core` (`default-features = false`, 0 external deps) and talks `CPW1` (`SubmitJob` + `SubmitBuildJob`) to `cellproof daemon` over VirtIO `--watch-dir` or TCP.
- **Haily / Omy / Claude Code / OpenCode / Codex / Cursor / Antigravity:** Single-binary Rust gates (`cellproof gate pre-tool`, `cellproof gate stop`, `cellproof gate pre-commit`) enforce human-signed `spec.lock` (passphrase-encrypted Ed25519 or OpenSSH/FIDO2) identically across Windows, macOS, Linux, and CellOS.
- **Optional Host-Pinned MCP (`--features mcp`):** Exposes strictly 9 host-pinned, workspace-confined read/verify/diagnose/hunt tools (`proof_scan`, `proof_verify`, `proof_check_receipt`, `proof_explain_spec`, `proof_check`, `proof_cegis_diagnose`, `proof_infer_spec`, `proof_inspect_bin`, `proof_hunt`); blocks path traversal/symlink escapes and never exposes `lock-spec`, `keygen`, `fuzz`, or `sign-bin`.

---

## Source-Layer Bug Detection & Verification (`v0.18.0` – `v0.20.0`)

```bash
# 1. Zero-Spec Symbolic Bug Hunter (0 .spec.toml needed, exact crashing line + concrete inputs, SARIF 2.1.0)
cellproof hunt src/ --format text
cellproof hunt src/ --format sarif > cellproof-hunt.sarif

# 2. Hybrid Dynamic Spec-Guided Property Fuzzer + ASAN/UBSAN (probabilistic V1 max; catches heap/pointer/Vec bugs)
cellproof fuzz src/parser.c --fn parse_packet --runs 2000 --sanitizer address,undefined --json
cellproof fuzz src/app.rs --spec .agents/specs/app.spec.toml --fn process_batch --runs 1000
```

- **Zero-Spec Bug Hunter (`cellproof hunt`, `v0.18.0`):** Automatically scans Rust, Zig, C, C++, Python, and TypeScript sources without any spec file, proving safety via 2-stage incremental `cellproof-qfbv-cdcl+rup` (`VerifiedSafe`) or pinpointing exact crashing lines (`BugFound` with 0% false positives) across panics (`panic!`, `.expect()`, `unreachable!`, `@panic`, `abort()`, `raise`, `throw`), overflows, div-by-zero, shift UB, and array/slice OOB.
- **Application-Level `source_qfbv` & Spec Language v2.1 (`v0.19.0`):** Adds symbolic bounded slices (`&[T]`, `&mut [T]`, `[T; <= N]`, `[]const T`, `list[T]`, `T[]`, subslicing `s[a..b]`, `.is_empty()`, `.first()`, `.last()`, `.get(i)`), loop `break`/`continue`/`loop`/`for x in slice`, automatic module-local `struct` discovery + Rust `impl` methods, tuple destructuring, and integer/bitwise/Option/Result intrinsics (`.checked_*`, `.overflowing_*`, `.clamp`, `.count_ones`, `.leading_zeros`, `.is_power_of_two`, Zig `@*`, C `__builtin_*`).
- **Hybrid Dynamic Property Fuzzer + `ASAN`/`UBSAN` (`cellproof fuzz`, `v0.20.0`):** Seeds boundary witnesses from `.spec.toml` and executes C/C++ under `-fsanitize=address,undefined`, Rust under `-C overflow-checks=on` + `catch_unwind`, Zig under `-OReleaseSafe`, and Python under `python3`. Strictly capped at `V1` (`DynamicPassed`) or `V0` (`Counterexample`) — NEVER grants `V2+`.

---

## v0.3.0 Phase-1 Soundness & Production Hardening

- **Multi-File Merkle Source Closure & Full Artifact Freshness:** `discover_source_closure` follows Rust `mod`, C/C++ `#include "..."`, Zig `@import("...")`, Python local imports, and `Cargo.toml`/`build.zig` project trees; `verify_receipt_freshness` validates `artifact_sha256` on **all** receipts carrying an `artifact_path` (`V1`..`V4`), catching tampered non-V4 binaries and mutated helper modules.
- **ABI-Ordered Parameter Extraction & Auto-Synthesized Contract Harnesses:** `extract_function_param_order` + `extract_toml_params_key_order` preserve exact ABI argument order (preventing `BTreeMap` alphabetical arg swaps), and `EsbmcAdapter`, `CrossHairMontyAdapter`, `KaniAdapter`, and `VerusAdapter` automatically synthesize contract harnesses enforcing `.spec.toml`'s `requires`/`ensures`.
- **Multi-File `CPW1` Build Bundling & Extended `RT-03` Guard:** `cellproof build --runner daemon` packages full multi-file source closures (e.g. `Cargo.toml` + `src/*.rs`); `bundle_guard` blocks malicious `build.zig` (`addSystemCommand`, `std.process.Child`, `@embedFile("/` / `"../`) as `RT03_ZIG_BUILD_EXEC` and external `Makefile`/`CMakeLists.txt`/`configure` scripts as `RT03_EXTERNAL_BUILD_SCRIPT`.
- **End-to-End Manual Proof Fallback (`--allow-partial`):** `cellproof verify --allow-partial --residuals residuals.toml --manual-lean proof.manual.lean` routes `SubsetRefused` targets through `verify_with_manual_fallback` (`lean --trust=0` + `#print axioms` + `leanchecker`) to emit honest `PartialVerified` receipts.
- **Hardened Concurrent `CPW1` Daemon:** Refuses startup (exit `2`) without `--worker-key` / `CELLPROOF_WORKER_KEY` (or explicit `--dev-insecure-key`), serves concurrent TCP clients (capped at 8 worker threads), and wires `CancelVerifyJob` through `ActiveJobRegistry` + `CancelToken` to immediately kill in-flight prover/compiler subprocesses.

---

## v0.4.0 Phase-2 Zero-Z3 Built-in `QF_BV` CDCL Solver & Advanced `B2` Binary Verifier

- **Embedded Pure Safe-Rust `cellproof-qfbv-cdcl` (`qfbv_solver.rs`, 0 external deps):** Complete 2-watched-literal CDCL SAT solver (1-UIP conflict learning, LBD, VSIDS heap + phase saving, Luby restarts) paired with a hash-consed AIG/Tseitin arbitrary-width bitvector bit-blaster (`add/sub/mul/udiv/urem/sdiv/srem`, barrel shifts, comparisons, `ite`). Proves `B2` binary obligations mathematically across all $2^{64}$ inputs at **`V3` (`binary_equiv`)** and runs universal `WeakSpec`/non-vacuity checks completely offline without installing `z3` (reported as built-in `OK` by `cellproof toolchain status`).
- **RISC-V 64 (`RV64IMAC` / `Riscv64Lp64`) Binary Lifter:** Full 32-bit `RV64IM` + 16-bit compressed `RVC` instruction decoding for native CellOS `riscv64gc` binaries.
- **Bounded Loop Unrolling + Unwinding Assertions:** Unrolls backward branches up to `MAX_LOOP_UNROLL = 16` with constant dead-branch pruning and CBMC/Kani-style unwinding assertions (`requires && (unwind_fail || !ensures)`), proving bounded loops soundly at `V3` and refuting under-constrained loops.
- **Intra-Binary `CALL`/`BL`/`JAL` & Tail-Call Inlining:** Resolves internal helper symbols via `no_std` `extract_binary_function_by_addr` up to `MAX_CALL_DEPTH = 4` across ELF64, PE32+, and Mach-O 64.
- **Symbolic Stack & Array Memory (`QF_ABV`):** Byte-addressed store-load forwarding with concrete-address fast path and exact McCarthy `ite`-chain symbolic indexing (`arr[idx]`) across `x86_64`, `aarch64`, and `riscv64`.

---

## v0.5.0 Phase-3 Proof-Carrying Executables (PCE), Zero-LLVM Toolchain Pack & Auto-CEGIS

- **`CPRF` v2 Ed25519-Signed Proof-Carrying Executables (`cellproof-core::pce`, `#![no_std]`):**
  - 192-byte Ed25519-signed attestation (`.note.cellproof.v2` on ELF64, `.cprfv2`/`__cellproof_v2` or `CPRFSIG2` trailer on PE32+/Mach-O 64) cryptographically binding `assurance_level`, `receipt_sha256`, `spec_sha256_prefix`, and canonical `code_image_sha256` (covering executable segments/sections and security headers while remaining invariant to non-loadable proof notes).
  - Bare-metal **CellOS ELF Loader Exec Gate** (`cellproof_core::pce::verify_pce_at_exec`, compiles cleanly on `riscv64gc-unknown-none-elf --no-default-features --features signing`) rejects tampered code (`CodeImageTampered`), forged notes (`InvalidPceSignature`), untrusted keys (`UntrustedPceSigner`), and note transplants.
  - CLI commands: `cellproof sign-bin`, `cellproof verify-bin --pubkey <pub> --require V3`, `cellproof build --sign`, and `cellproof receipt <binary> --pubkey <pub>`.
- **Portable Zero-LLVM Toolchain Pack Manager (`cellproof-engine::toolchain_pack`):**
  - `cellproof toolchain pack <dir> --out <pack.tar.gz>` and `cellproof toolchain install --zero-llvm [--dry-run | --bundle <tar.gz> --sha256 <hex> | --url https://... --sha256 <hex>] [--cellos-system]` manage portable Tier-2 Zero-LLVM toolchains (`~/.cellproof/toolchains` or CellOS `/system/toolchains`) with mandatory SHA-256 verification, pre-extract `RT-03` Tar-Slip & symlink refusal, and generated `toolchain-pack.toml` + `env.sh` + `env.ps1`.
- **Auto-CEGIS SDK & CLI (`cellproof-engine::cegis`):**
  - `cellproof cegis diagnose <entry> --spec <spec.toml> [--binary <bin>] --json` emits structured, Spec-Guard-hardened `CegisFeedbackPacket` JSON (concrete counterexamples, ordered ABI params, repair directives, forbidden mutations).
  - `cellproof cegis run <entry> --spec <spec.toml> --agent-cmd "<cmd>" --max-iters 5` orchestrates a closed `AntiCheat + Subset -> FastNative Compile + B2 (cellproof-qfbv-cdcl V3) -> Counterexample -> Synthesize -> Re-Verify` loop with automatic rollback on failure.

---

## v0.6.0 Phase-4 Offline Multi-Language Source Symbolic Verifier (`V2`), `CellProofRiscv64` (`V4`), & Incremental `cellproof check`

- **Built-in Zero-Prover Source Symbolic Verifier (`cellproof-engine::source_qfbv`, `V2` Offline across ALL 6 Languages):**
  - Powered directly by the embedded Pure Safe-Rust `cellproof-qfbv-cdcl` solver (0 external tools required), automatically verifying pure **Python (`Monty`)**, **TypeScript (`ts_pure`)**, **Rust**, **Zig** (even without a manual `.zean.lean`), **C**, and **C++** functions at **`V2`** whenever external provers (`crosshair`, `z3`, `verus`, `kani`, `esbmc`, `lean`) are unavailable.
  - Supports `if`/`elif`/`else` & ternary expressions, bounded `while`/`for` loop unrolling with sound CBMC/Kani unwinding assertions, intra-file pure helper calls, checked arithmetic overflow & division-by-zero traps, Rust `.wrapping_*`/`.saturating_*`/`.min`/`.max` methods, Python floor division `//` & `%`, and 66-bit envelope checks for unbounded `int`/`bigint` (failing closed on unmodeled constructs).
- **`CellProofRiscv64` Foundational Lean 4 `V4` Package & Multi-Arch `V4` Lifter (`lean/cellproof-riscv64`, `x86_elf_v4.rs`):**
  - Adds complete bit-precise `RV64IMAC` Lean 4 ISA + LP64 ABI semantics (`CellProofRiscv64.IsaSubset` & `CellProofRiscv64.Lp64Abi`) and Pure Safe-Rust `lift_riscv64_bytes_to_lean` (`RV64IM` + 16-bit `RVC` compressed instructions + branch PC resolution) alongside `CellProofX86` and `CellProofArm64` (upgraded with branch lifting), bringing `V4` parity to all 3 architectures (`x86_64`, `aarch64`, `riscv64`).
- **Multi-Function Specs (`[[functions]]`) & Incremental Workspace Suite (`cellproof.toml` + `cellproof check`):**
  - `.spec.toml` now supports `[[functions]]` arrays (100% backward compatible) so `verify`, `build`, `inspect-bin`, and `daemon` verify all exported functions in a binary/module and aggregate their obligations into `ProofReceipt` and `CPRF` v1/v2 PCE notes.
  - `cellproof check [--manifest cellproof.toml] [--sign] [--force] --json` verifies an entire multi-language workspace (or auto-discovers `.agents/specs/*.spec.toml`) with Merkle-freshness incremental caching (`< 1 ms` cache hits on unchanged targets; automatic re-verification only on modified targets).

---

## v0.7.0 Phase-5 Real-World `source_qfbv` (`match`/`switch` + `QF_ABV` Arrays + Cross-File Helpers), `cellproof infer-spec` & Release CI

- **Upgraded Multi-File `source_qfbv` (`crates/cellproof-engine/src/source_qfbv.rs`):**
  - **Cross-File Helper Inlining:** Uses `discover_source_closure` to parse and inline pure helper functions from imported sibling modules (`mod helper;` / `helper::fn(...)`, `#include "helper.h"`, `@import("helper.zig")`, `from util import ...`, `util.fn(...)`) across all 6 languages.
  - **`match` / `switch` Support:** Models Rust `match` (expressions + inclusive range patterns `a..=b`), Zig `switch` (`a...b`), C/C++/TypeScript `switch` (rejecting unsafe fallthrough), and Python 3.10+ `match`/`case`, failing closed on non-exhaustive switches.
  - **Fixed-Size Symbolic Arrays (`QF_ABV`) with Automatic Out-of-Bounds Traps:** Supports array literals/repeats (`[e0, e1]`, `[0; N]`, C `T arr[N] = {...}`), symbolic reads/writes (`arr[idx]`, `arr[idx] = val`), `.len()`/`len(arr)`, and exact `0 <= idx < len` bounds checking that produces concrete counterexamples for any reachable OOB index.
- **Automated Specification Inference (`cellproof infer-spec`, `spec_infer.rs`):**
  - Mines safe preconditions (`requires`), exact algebraic / branching / relational postconditions (`ensures`), `WeakSpec` strength status, and concrete witnesses from existing pure source files, rendering single- or multi-function (`[[functions]]`) `.spec.toml` drafts for human review.
  - Hardened in `cellproof gate pre-tool`: AI agents are blocked from passing `--out .agents/specs/...` to `cellproof infer-spec`, while read-only `cellproof infer-spec <file> --json` remains permitted.
- **Multi-Function `CPW1` `VerifyJobRequest` Parity & Cross-Platform Release CI:**
  - `cellproof daemon` now resolves all `[[functions]]` entries on both `VerifyJobRequest` and `BuildJobRequest`, aggregating obligations and failing closed if any function fails.
  - Updated [.github/workflows/ci.yml](.github/workflows/ci.yml) with bare-metal `riscv64gc-unknown-none-elf --features signing` verification and added [.github/workflows/release.yml](.github/workflows/release.yml) for 5-target (`linux-x86_64`, `linux-aarch64`, `macos-aarch64`, `macos-x86_64`, `windows-x86_64`) self-audited release builds.

---

## v0.8.0 – v0.10.0 Phases 6–8 — Hardened Gates, Spec Language v2, `.rodata` B2, Auto-`V4`, Parallel SARIF/JUnit `check`, Watch Mode & CellOS Reference Suite

- **P0 Security Hardening of `cellproof gate` (`v0.8.0`, `cmd_gate.rs`):**
  - Enforces **1-to-1 `spec.lock` -> `ProofReceipt` coverage** in both `cellproof gate stop` and `cellproof gate pre-commit` (`SpecCoverageGap` if any locked spec lacks a fresh receipt meeting `--require`).
  - Adds lexical path normalization (`.agents/./specs`, `src/../.agents/specs`), recursive JSON/MultiEdit & `apply_patch` unified-diff header scanning without false-positiving on plain documentation content, and expanded shell mutation blocking (`git checkout/restore/reset/clean/apply`, `perl`, `ln`, `tar`, `unzip`, `rsync`).
- **Specification Language v2 (`v0.8.0`, `vacuity_ast`, `qfbv_solver`, `source_qfbv`, `binary_verify`):**
  - Supports **structs/tuples** (`{ rights: u64, badge: u64 }`, `(u64, u64)`, 2-register ABI struct return `rax:rdx`/`x0:x1`/`a0:a1`), **mutable references/pointers** (`&mut T`, `*mut T`, `old(x)` pre/post state), **fixed arrays/slices** (`&mut [u64; N]`, `arr[idx]`, `arr.len`), and **bounded quantifiers** (`forall(i, lo, hi, body)` / `exists(i, lo, hi, body)`).
- **`.rodata` / `.rdata` / `__const` PC-Relative `B2` & Word-Level `BvSolver` Narrowing (`v0.8.0`):**
  - `cellproof_core::binary::extract_readonly_sections` (`#![no_std]`) maps read-only sections across ELF64, PE32+, and Mach-O 64 into `SymMemory` (with write-protection traps) alongside `x86_64` RIP-relative, `aarch64` `ADR`/`ADRP`, and `riscv64` `AUIPC` decoding, plus word-level power-of-2 fast paths and `effective_unsigned_width` bit-width narrowing in `qfbv_solver.rs`.
- **Zero-Manual-Proof Automated `V4` (`--v4-auto`), Parallel `check -j` + SARIF/JUnit & Modular Submodules (`v0.9.0`):**
  - `cellproof verify --v4-auto` automatically synthesizes Lean 4 `bv_decide` theorems (`CellProofX86` / `CellProofArm64` / `CellProofRiscv64`) directly from `.spec.toml` + compiled binary and runs `lean --trust=0` + `#print axioms` + `leanchecker`.
  - `cellproof check -j <N> --format <text|json|sarif|junit>` executes independent workspace targets in parallel (preserving deterministic output order) and emits SARIF 2.1.0 & JUnit XML CI reports.
  - Split `binary_verify/` (`mod.rs`, `decoders.rs`, `sim.rs`, `tests.rs`) and `source_qfbv/` (`mod.rs`, `parser.rs`, `exec.rs`, `tests.rs`) into cohesive submodules.
- **CellOS Reference Verification Suite & Continuous Watch Mode (`v0.10.0`):**
  - Added self-contained 4-language [examples/cellos-reference/](examples/cellos-reference/README.md) (`cspace.rs`, `charge_journal.c`, `frame_guard.zig`, `policy_monty.py` + Ed25519-signed `spec.lock`).
  - Added zero-dependency incremental `cellproof check --watch [--poll-ms 500] [--max-cycles N]`.

---

## v0.11.0 Phase-9 — Protocol Crypto Closure, MCP Confinement & Parity, Receipt Lock-Binding & CI/Release Hardening

- **Full-Payload `CPW1` HMAC-SHA256 Authentication & `Cpw1Client` Verification (`wire.rs`, `daemon.rs`, `daemon_client.rs`):**
  - Added Tier-1 `#![no_std]` `VerifyJobReply::{compute,sign,verify}_worker_hmac` (`CPW1-VERIFY-REPLY-V2\0`) and `BuildJobReply::{compute,sign,verify}_worker_hmac` (`CPW1-BUILD-REPLY-V2\0`) authenticating every field (including `assurance`, `proof_note`, `obligations`, `artifact_sha256`, and `artifact_bytes`) without altering frozen wire struct layouts.
  - `Cpw1Client` enforces reply `job_id` matching, constant-time HMAC verification (`--worker-key` / `CELLPROOF_WORKER_KEY`), and `sha256(artifact_bytes) == artifact_sha256`; `daemon` verifies `source_bundle_sha256` and propagates `"strict_spec"` from `CPW1` bundles.
- **Receipt & PCE `--lock` Spec-Binding (`cmd_receipt.rs`):**
  - `cellproof receipt <target> --lock spec.lock` now enforces that JSON `ProofReceipt` (`spec_path` + `spec_sha256`) and binary `CPRF` v1/v2 PCE (`spec_sha256_prefix`) attestations match an active entry pinned inside `spec.lock` (`UnpinnedSpec` on unpinned or rotated specs).
- **MCP Workspace Path Confinement & 8-Tool Parity (`mcp.rs`):**
  - Enforces two-layer lexical + canonical symlink confinement (`resolve_confined_path`) blocking `..`, absolute paths, Windows drives, and symlink escapes outside `--project-root`, expands forbidden override keys, and adds host-pinned `proof_check`, `proof_cegis_diagnose`, `proof_infer_spec`, and `proof_inspect_bin`.
- **Threat Model & CI/Release Hardening (`docs/THREAT_MODEL.md`, `ci.yml`, `release.yml`):**
  - Added [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md), migrated `macos-x86_64` release cross-builds off retired `macos-13` onto `macos-14` with native host `inspect-bin`, added `examples/cellos-reference` dogfood checks and a `lean-v4` (`lake build` across `CellProofX86`, `CellProofArm64`, `CellProofRiscv64`) job to CI.

---

## v0.12.0 Phase-10 — Incremental CDCL, `Option`/`Result`/Enum Verification, Lean V4 & `--v4-auto` Parity, and Tri-Arch Differential Fuzzing

- **Incremental Assumption-Based CDCL & Multi-Query Solver Reuse (`qfbv_solver.rs`, `vacuity_smt.rs`):**
  - Added `CdclSolver::solve_with_assumptions` and `BvSolver::solve_with_assumptions` with level-0 `add_clause` reset so learnt conflict clauses and Tseitin circuits are reused across sequential queries.
  - Upgraded `check_weak_spec_qfbv` (including composite `Option`/`Result` candidates) and added offline `explain_spec_witnesses_qfbv` blocking-clause witness enumeration (`cellproof explain-spec` without requiring `z3`).
- **`Option<T>`, `Result<T, E>`, Zig `?T`, and Integer `enum` Verification (`vacuity_ast.rs`, `source_qfbv/*`):**
  - Extended Spec Language v2 with `Option<T>`, `?T`, `Result<T, E>`, `.is_some()`/`.is_none()`/`.is_ok()`/`.is_err()`/`.unwrap()`/`.ok`, and `Some(v)`/`None`/`null`/`Ok(v)`/`Err(e)` desugaring.
  - Added full offline `V2` symbolic execution for Rust `Option`/`Result` (`match`, `if let`, `?`, `.unwrap()`, `.unwrap_or()`), Zig `?T` (`null`, implicit `T -> ?T`, `orelse`, `orelse return`, `if (opt) |v|`, `.?`, `.variant`), and Rust/Zig/C/C++ integer `enum`s with panic-safety counterexamples on unsafe `.unwrap()`/`.?`. Binary `B2`/`V4` layers fail closed on `Option`/`Result` (unspecified `#[repr(Rust)]` ABI).
- **Lean 4 V4 Package & `--v4-auto` Parity (`lean/cellproof-{x86,arm64,riscv64}`, `x86_elf_v4.rs`):**
  - Added `stepProgPair` and full ABI arities (`runSysV0..6` / `runSysVPair0..6`, `runWin64_0..4` / `runWin64Pair0..4`, `runAapcs0..8` / `runAapcsPair0..8`, `runLp64_0..8` / `runLp64Pair0..8`), expanded `CellProofArm64` ISA (`movn`, `movk`, `mvn`, `bic`, `orn`, `eon`, `ands`, `tst`, `mul`, `udiv`, `sdiv`, `lsl`/`lsr`/`asr`, `csinc`/`csinv`/`csneg`, `cbz`/`cbnz`, 32-bit `subFlags`), and added `auipc` to `CellProofRiscv64`.
  - Upgraded `--v4-auto` to flatten 1–2 register immutable struct/tuple params & returns, handle `bool` ABI invariants, and lift the expanded AArch64/RISC-V instruction sets (and fixed an AArch64 `LSRV`/`ASRV` decode mask bug in `binary_verify/decoders.rs`).
- **Deterministic Tri-Arch & Solver Differential Fuzzing (`diff_fuzz.rs`):**
  - Added 3 seeded differential equivalence harnesses verifying 256 `QF_BV` bit-blaster cases across `8/16/32/64`-bit widths, 480 incremental vs standalone `CdclSolver` queries, and 72 compiled `x86_64`/`aarch64`/`riscv64` (`RV64IM`+`RVC`) binaries across concrete simulation, offline `B2` `V3` proofs, mutation refutation, and Lean `V4` lifting.

---

## v0.13.0 Phase-11 — Fat Mach-O All-Slice Hardening, 68-Bit Unified B2, `#![no_std]` RUP Proof Checker, Key Revocation & `M-of-N` Quorum

- **P0 Fat/Universal Mach-O All-Slice Hardening & Hashing (`pce.rs`, `binary/macho64.rs`):**
  - `compute_executable_image_digest` hashes **every** slice in `0xCAFEBABE` Fat Mach-O containers under `"CELLPROOF-FATMACHO64-IMG-V2\0"` (rejecting overlapping or non-Mach-O64 slices); `inspect_binary_for_arch` intersects security hardening and unites banned imports across all slices.
- **Unified 68-Bit Signed Mathematical Contract Semantics & Modular Builtins (`vacuity_ast.rs`, `qfbv_solver.rs`, `source_qfbv`, `binary_verify/smt.rs`):**
  - Layer `B2` (both Z3 SMT-LIB2 and built-in `BvSolver`) evaluates contracts in 68-bit signed two's-complement math — matching `vacuity_ast` and `source_qfbv` — refuting unguarded 64-bit hardware overflows (`result == a + b`), while adding explicit `wrap64(x)`, `wrapping_add`, `wrapping_sub`, and `wrapping_mul` builtins.
- **Independent `#![no_std]` RUP UNSAT Proof Checker (`cellproof_core::rup`, `cellproof-qfbv-cdcl+rup`):**
  - Removes the CDCL SAT solver from the TCB: every `Unsat` derivation from `CdclSolver`/`BvSolver` is independently verified by a 0-dep 2-watched-literal RUP checker before `V2` or `V3` is granted (also verified across all `diff_fuzz` queries).
- **Key Revocation List (`.cellproof/revoked.pub`) & Multi-Maintainer `M-of-N` Quorum Co-Signing (`spec_guard.rs`, `pce.rs`, `cmd_lock.rs`, `cmd_binary.rs`):**
  - Supports multi-key `.cellproof/maintainer.pub`, `lock-spec --cosign` (`# cosig_ed25519:`), `verify-lock --threshold <M> --revoked <file>`, `verify-bin --revoked <file>`, `cellproof revoke-key` (blocked in `gate pre-tool`), and `[workspace] threshold` / `revoked` in `cellproof.toml`.
- **Modularization, `cellproof doctor`, MSRV `1.89` & `SPECIFICATION_V1`:**
  - Split oversized modules (`cli_tests.rs`, `binary/{mod,elf64,pe64,macho64}.rs`, `adapters/lean_v4/{mod,lifters,auto_driver}.rs`, `binary_verify/{mod,sym_dag,smt}.rs`) with 100% public API compatibility, added `cellproof doctor`, pinned `rust-version = "1.89"`, and published [docs/SPECIFICATION_V1.md](docs/SPECIFICATION_V1.md) and [CHANGELOG.md](CHANGELOG.md).

---

## v0.14.0 – v0.17.0 Phases 12–15 — Trust-Chain Closure, Mathematical/ISA Soundness, Modularity & Pre-1.0 LTS Readiness

- **Security & Trust-Chain Closure (`v0.14.0`):** Pre-allocation `rup.rs` ceilings, `AmbiguousPceAttestation` dual-note refusal, full PE32+/Mach-O header & load-command digesting, structured-TOML `bundle_guard`, fail-closed `spec.lock` (`MissingPubKey` / `UnpinnedSpec` / `threshold` / `revoked`), hardened `CPW1` daemon & MCP, and expanded `gate`/`doctor` trust-root coverage.
- **Mathematical & ISA Soundness (`v0.15.0`):** Dynamic arbitrary-width contract lowering (`lower_contract_expr_dyn` up to 256 bits), 132-bit `source_qfbv`, `floor_div`/`floor_mod` vs truncated `/` `%`, C `< 32`-bit promotion, `ET_REL` relocation refusal, exact `FlagOp` carry/overflow & `MulWide` + `#DE` traps + `SymMemory` bounds in `B2`, and fail-closed `V4` / external adapter harnesses.
- **Modular Summaries, OS Sandbox, `#![no_std]` DWARF & Tri-Arch `V4` (`v0.16.0`):** `O(1)` `CalleeContractSummary` inter-procedural proofs (`V2` & `V3`), OS-level `cellproof sandbox` (`bwrap` / `sandbox-exec` + pre/post attestation), `#![no_std]` DWARF v2–v5 `.debug_line` source-line mapping on `B2` counterexamples, and `CellProofArm64`/`CellProofRiscv64` stack/rodata/ADDS/SUBS parity.
- **Pre-1.0 LTS Readiness & Developer Experience (`v0.17.0`):**
  - **Zero-Dep Language Server (`cellproof lsp`):** Stdio LSP 3.17 server (`Content-Length` framed, 0 extra deps) delivering `< 1 ms` live Anti-Cheat, Subset, `.spec.toml` Vacuity/WeakSpec/lock-drift diagnostics and Markdown contract/receipt `hover` cards.
  - **Incremental Monorepo & Shared Proof Cache (`cellproof check --changed [--base <rev>] --cache-dir <dir>`):** Git-diff target filtering with trust-root invalidation + `CELLPROOF-PROOF-CACHE-V1` content-addressed receipt cache (`CELLPROOF_CACHE_DIR`), re-verifying freshness on every hit.
  - **Total-Correctness Inductive Loop Invariants (`source_qfbv`):** Unbounded `while` loop verification via `loop_invariant(...)` / `loop_invariant!(...)` + mandatory verified `loop_decreases(...)` termination measure.
  - **External DRAT/DIMACS Proof Export (`cellproof_core::rup`):** `#![no_std]` `to_dimacs_cnf`, `to_drat_text`, and `from_dimacs_and_drat` for external SAT proof checkers (`drat-trim`, `cake_lpr`), verified by the expanded 4th differential fuzzing harness (`diff_fuzz.rs`).
  - **Supply-Chain, Static Musl Releases & Canonical Docs:** `cargo-deny` CI job, static Linux `x86_64`/`aarch64` musl release binaries, SLSA build provenance attestation (`actions/attest-build-provenance@v2`), container-safe Cargo/Zig scratch & env mapping, and canonical [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md).

---

## Licensing

Dual-licensed under **Apache-2.0 OR MIT** ([LICENSE-APACHE](LICENSE-APACHE), [LICENSE-MIT](LICENSE-MIT)).
`cellproof-core/src/wire.rs` preserves its upstream `SPDX-License-Identifier: Apache-2.0` notice from Cellos `libs/wire/src/verify.rs`.
