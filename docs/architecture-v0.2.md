# CellProof v0.2 Architecture — Multi-Language Verification, Hybrid Cross-Compilation, and Universal Agent Integration

CellProof v0.2 extends the 3-tier Pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 C/C++ FFI) architecture to deliver end-to-end **source + binary verification**, **hybrid cross-platform compilation** (including compiling Windows/Linux/macOS applications from CellOS), and **single-binary cross-platform OS & AI agent integration**.

---

## 1. 3-Tier Pure Safe-Rust Architecture

| Tier | Crate | Environment | v0.2 Capabilities |
|---|---|---|---|
| **Tier 1** | `cellproof-core` | `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, `default = []` (**0 external deps**) | `CPW1` wire codec (verify + build/verify jobs), multi-language anti-cheat & subset gates, non-vacuity AST, `ProofReceipt` v1 + 64-byte `CPRF` note codec, `SignedSpecLock`, and **multi-format binary parser** (`ELF64`, `PE32+`, `Mach-O 64` + Universal/Fat, `x86_64` / `aarch64` / `riscv64`, hardening audit, cross-format `CPRF` note extraction/embedding). |
| **Tier 2** | `cellproof-engine` | `std`, Pure Safe Rust, Linux / macOS / Windows / CellOS userspace | Cross-platform `CommandRunner` (`LocalSandboxedRunner`, path-mapped `WslRunner`, workspace-mounted `ContainerRunner`, `Cpw1Client` remote daemon), SMT-LIB2 non-vacuity & mutation sanity, **Multi-Layer Binary Verifier (`B1` + `B2` SMT `QF_BV` + Multi-Format `V4` Lean 4)**, and **Hybrid Cross-Platform Compiler (`CrossCompiler`)**. |
| **Tier 3** | `cellproof-cli` | Standalone static binary (`cellproof`) | `init`, `keygen`, `lock-spec`, `verify-lock`, `scan`, `verify` (source + `--binary`), `build` (`--target` / `--all-platforms`), `inspect-bin`, `explain-spec`, `receipt` (JSON + ELF/PE/Mach-O `CPRF`), `daemon` (`CPW1` verify + build), **Rust-native `gate`** (`pre-tool`, `stop`, `pre-commit`), **Universal `agent install`** (CellOS, Haily, Omy, Claude, Codex, Cursor, OpenCode, Antigravity, Git), and optional host-pinned MCP (`--features mcp`). |

---

## 2. Language Verification & Binary Matrix

| Language | Source Verification | Cross-Compile | Binary Verification (`B1` / `B2` / `V4`) | Embedded `CPRF` Note |
|---|---|---|---|---|
| **Rust** (`rust`, `rust-kani`) | Verus (`V2`), Kani (`V1`) | `rustc` / `cargo` + Zig cross-linker | `B1` + `B2` (`z3-qfbv`) + `V4` (Lean 4) | Yes (ELF64 / PE32+ / Mach-O 64) |
| **Zig** (`zig`) | Zig typecheck + Zean / Lean 4 (`V3`) | `zig build-exe` / `zig build-lib` (`-OReleaseSafe`) | `B1` + `B2` (`z3-qfbv`) + `V4` (Lean 4) | Yes (ELF64 / PE32+ / Mach-O 64) |
| **C** (`c`) | CN (Cerberus) / ESBMC (`V2`) | `zig cc` (fallback `clang`/`gcc`) | `B1` + `B2` (`z3-qfbv`) + `V4` (Lean 4) | Yes (ELF64 / PE32+ / Mach-O 64) |
| **C++** (`cpp`) | ESBMC C++17 + `clang++ -E` (`V2`) | `zig c++` (fallback `clang++`/`g++`) | `B1` + `B2` (`z3-qfbv`) + `V4` (Lean 4) | Yes (ELF64 / PE32+ / Mach-O 64) |
| **Python** (`python`, Monty subset) | CrossHair + Z3 (`V2`) | **No** (refused with `SourceOnlyLanguage`) | **No** (source-verified only) | No |
| **TypeScript** (`typescript`, optional `ts_pure`) | SMT-LIB2 `z3 -in` (`V2`) | **No** (refused with `SourceOnlyLanguage`) | **No** (source-verified only) | No |

---

## 3. Hybrid Cross-Platform Compiler Architecture

CellProof supports building applications targeting **Windows**, **Linux**, **macOS**, and **CellOS** from any host OS (including running on CellOS itself):

### Canonical Target Matrix

| Shorthand | Rust Triple | Zig Triple | Binary Format | Calling ABI |
|---|---|---|---|---|
| `windows-x64` | `x86_64-pc-windows-gnu` | `x86_64-windows-gnu` | PE32+ (`pe64`) | `Win64` (`rcx, rdx, r8, r9 -> rax`) |
| `windows-arm64` | `aarch64-pc-windows-gnullvm` | `aarch64-windows-gnu` | PE32+ (`pe64`) | `Aapcs64` (`x0..x7 -> x0`) |
| `linux-x64` | `x86_64-unknown-linux-musl` | `x86_64-linux-musl` | ELF64 (`elf64`) | `SysVAmd64` (`rdi, rsi, rdx, rcx, r8, r9 -> rax`) |
| `linux-gnu-x64` | `x86_64-unknown-linux-gnu` | `x86_64-linux-gnu` | ELF64 (`elf64`) | `SysVAmd64` |
| `linux-arm64` | `aarch64-unknown-linux-musl` | `aarch64-linux-musl` | ELF64 (`elf64`) | `Aapcs64` |
| `macos-x64` | `x86_64-apple-darwin` | `x86_64-macos-none` | Mach-O 64 (`macho64`) | `SysVAmd64` |
| `macos-arm64` | `aarch64-apple-darwin` | `aarch64-macos-none` | Mach-O 64 (`macho64`) | `Aapcs64` |
| `cellos-x64` | `x86_64-unknown-none` | `x86_64-freestanding` | ELF64 (`elf64`) | `SysVAmd64` |
| `cellos-arm64` | `aarch64-unknown-none` | `aarch64-freestanding` | ELF64 (`elf64`) | `Aapcs64` |
| `cellos-riscv64` | `riscv64gc-unknown-none-elf` | `riscv64-freestanding` | ELF64 (`elf64`) | `Riscv64Lp64` |

### Dual-Mode Build Strategy (`fast-native` Zero-LLVM vs `max-opt` LLVM/Tier-3)

Because CellProof's `B1 + B2` binary verifier performs automated machine-code translation validation on every emitted artifact, lightweight non-LLVM backends are soundness-checked on every build:

1. **Mode 1 — `fast-native` (Zero-LLVM, CellOS Tier-2 Native Ready):**
   - **Zig:** `zig -fno-llvm` (+ `-fno-lld` on ELF/Mach-O using Zig's self-hosted ELF & Mach-O `zld` linkers; works with ~8 MB Zig built via `-Denable-llvm=false`).
   - **C:** Priority ladder `tcc` / `x86_64-win32-tcc` (TinyCC ~200 KB emitting ELF & Windows PE directly) → `cproc` + `qbe` (ELF64 & Mach-O 64 `x86_64`/`arm64`/`riscv64`) → `zig cc -fno-llvm` (Aro C frontend) → non-LLVM `gcc`.
   - **Rust:** `rustc-clif` / `cargo-clif` (Pure-Rust `rustc_codegen_cranelift`, 0 `libllvm`) paired with Pure-Rust `wild` linker on ELF or `cellproof zig-ld --no-llvm` cross-linker shim.
   - **C++:** Uses non-LLVM `g++ -O0` on host, or refuses cross-compilation under `--strict-zero-llvm` with automatic guidance to offload via `CPW1` Tier-3 (`--mode max-opt --runner daemon`).
2. **Mode 2 — `max-opt` (Max-Optimization Release, Local LLVM or Tier-3 `CPW1` Offload):**
   - Full optimizing pipelines (`zig -OReleaseSafe`, `zig cc/c++ -O2`, `rustc -C opt-level=3` / `cargo --release`) and full C++17 cross-compilation.
   - Uses built-in Pure-Rust `cellproof zig-ld` cross-linker shim to sanitize Apple `ld64` flags (`-arch`, `-liconv`, ELF `--as-needed`), rejects proprietary `windows-msvc` without an SDK cleanly (guiding to `windows-x64` / `windows-gnu`), and auto-escalates over `CPW1` (`--runner auto` + `CELLPROOF_WATCH_DIR`) when a CellOS Tier-2 node requests `max-opt` without local LLVM.
   - Re-signs Mach-O binaries ad-hoc via `codesign -f -s -` / `ldid -S` after in-place `__DATA,__cellproof` or `CPRF` embedding when available.

### Execution Modes (Hybrid Local + Remote `CPW1`)
1. **Local / CellOS Userspace Mode (`--runner local`, `wsl`, `docker`)**:
   - **Zig**: `zig build-exe` / `zig build-lib -dynamic` with `-OReleaseSafe` (keeping runtime safety enabled) and `-fno-strip` so symbols remain verifiable.
   - **C / C++**: `zig cc` / `zig c++` with bundled cross-sysroots (`musl`, `glibc`, `mingw-w64`, `darwin`), automatically falling back to host `clang`/`gcc` when compiling for the native host target without `zig`.
   - **Rust**: `rustc` / `cargo` using an auto-generated ephemeral Zig cross-linker wrapper (`-C linker=...` / `CARGO_TARGET_<TRIPLE>_LINKER`) for cross-OS targets, or direct `rustc`/`cargo` for the host target.
   - **Auto Artifact Kind**: Library modules without `main` automatically compile as shared libraries (`.so` / `.dll` / `.dylib`) with exported symbols preserved (`-Wl,--export-all-symbols` on Windows GNU) so verification inspects real compiled machine code.
2. **Minimal CellOS Offload Mode (`--runner daemon` via `CPW1`)**:
   - Bare-metal or constrained CellOS nodes link only `cellproof-core` (`no_std`, 0 external deps) and emit `CPW1` `BuildJobRequest` (`FrameKind = 4`) over TCP or VirtIO `--watch-dir` (`*.req.cpw1` -> `*.rep.cpw1`).
   - `cellproof daemon` audits the bundle via `RT-03 bundle_guard`, cross-compiles for the requested target triple(s), verifies source + binary (`B1` + `B2`), embeds the 64-byte `CPRF` proof note, signs `BuildJobReply` (`FrameKind = 5`) with HMAC-SHA256 `worker_sig_tag`, and streams the verified binary back to CellOS.

---

## 4. Multi-Layer Binary Verification (`B1` + `B2` + `V4`)

```text
Compiled Binary (ELF64 / PE32+ / Mach-O 64, x86_64 or aarch64)
  │
  ├─► Layer B1 (cellproof-core::binary, no_std, < 5 ms, 0 external tools)
  │     • Safe-Rust header, section, and symbol extraction (C / Rust / C++ / Zig)
  │     • Format & TargetTriple alignment check
  │     • Hardening audit: NX/DEP, PIE/ASLR, RELRO/CFG, banned unsafe imports
  │     • Cross-format 64-byte CPRF proof note extraction & validation
  │
  ├─► Layer B2 (cellproof-engine::binary_verify, automated, 0 manual Lean files)
  │     • Pure Safe-Rust ISA lifter: x86_64 (SysV & Win64) + AArch64 (AAPCS64)
  │     • Translates lifted function DAG + ContractSpec to SMT-LIB2 QF_BV
  │     • Z3 unsat => V3 `binary_equiv` Proved; sat => CounterexampleRecord
  │     • Offline fallback: deterministic ISA bitvector boundary simulator
  │
  └─► Layer V4 (cellproof-engine::adapters::x86_elf_v4, foundational kernel replay)
        • Extracts x86_64 function bytes from ELF64, PE32+, or Mach-O 64
        • Human-pinned v4_spec + Lean 4 `--trust=0` + `#print axioms` + `leanchecker`
```

### Cross-Format `CPRF` Proof Note Embedding
- **Extraction order (`extract_binary_proof_note`)**:
  1. Standalone 64-byte `CPRF` file.
  2. Universal loader-safe 80-byte authenticated trailer (`[64B CPRF note][b"CPRFTLR1"][u64 LE orig_len]`).
  3. ELF64 `.note.cellproof` section.
  4. PE32+ `.cprf` section.
  5. Mach-O 64 `__DATA,__cellproof` / `__cellproof` section.
- **Canonical `ProofReceipt` v1 compatibility**: Binary verification uses the existing schema v1 fields (`artifact_path`, `artifact_sha256`, `obligations` with `kind: "safety"` / `"binary_equiv"`), preserving 100% byte-for-byte parity with committed CellOS golden receipts.

---

## 5. Universal Cross-Platform OS & Agent Integration

### Rust-Native Gates (`cellproof gate`)
Eliminating `bash`, `python3`, and `find` dependencies makes Spec-Guard enforcement native on **Windows, macOS, Linux, and CellOS**:
- `cellproof gate pre-tool`: Parses stdin tool-call JSON across Haily, Omy, OpenCode, Claude Code, Codex, Cursor, and Antigravity schemas; blocks direct file writes or mutating shell commands targeting `.agents/specs`, `.cellproof`, `.git/hooks`, `.claude`, `.omy`, `.opencode`, or `.cursor` (exit code `2`).
- `cellproof gate stop`: Verifies Ed25519 `spec.lock` signature and recursively validates freshness & assurance level of every `*.proof.json` under `.agents/receipts/` (`allow_partial = false`).
- `cellproof gate pre-commit`: Pure-Rust Git pre-commit verifier.

### Universal Agent Installer (`cellproof agent install`)
Single command to wire `cellproof` into any OS or AI coding harness:
- `cellproof agent install --target cellos` -> `.cellproof/cellos.toml` (`CPW1` wire & cross-target manifest)
- `cellproof agent install --target haily` -> `.agents/skills/cellproof/SKILL.md` + `.agents/hooks/haily-hooks.json`
- `cellproof agent install --target omy` -> `.omy/skills/cellproof/SKILL.md` + `.omy/hooks/cellproof.json`
- `cellproof agent install --target opencode` -> `.opencode/skills/cellproof/SKILL.md` + `.opencode/hooks/cellproof.json`
- `cellproof agent install --target claude` -> `.claude/skills/cellproof/SKILL.md` + `.claude/hooks/cellproof-settings.json`
- `cellproof agent install --target cursor` -> `.cursor/rules/cellproof.mdc`
- `cellproof agent install --target codex` / `antigravity` -> `.agents/skills/cellproof/SKILL.md`
- `cellproof agent install --target git` -> `.git/hooks/pre-commit` delegating to `cellproof gate pre-commit`
- `cellproof agent install --target all` -> installs all applicable workspace integrations in one pass.

---

## 7. v0.3.0 Phase-1 Soundness, Multi-File & Daemon Hardening

Phase 1 closes six soundness and production-readiness gaps identified during the v0.2.0 architecture audit:

1. **Multi-File Merkle Source Closure & Universal Artifact Freshness (`freshness.rs`, `compiler.rs`, `cmd_verify.rs`):**
   - `discover_source_closure` resolves multi-file project trees (`Cargo.toml`, `build.zig`, directories up to depth 6 skipping build/VCS artifacts and symlinks) and local module/header imports (`mod`, `#include "..."`, `@import("...")`, Python local imports).
   - `verify_receipt_freshness` validates `artifact_path` and `artifact_sha256` whenever `artifact_path` is present across `V1`, `V2`, `V3`, and `V4` receipts (previously checked only for `V4`).
2. **ABI-Ordered Parameter Extraction (`subsets/mod.rs`, `cmd_verify.rs`):**
   - `extract_toml_params_key_order` preserves `[params]` declaration order before `BTreeMap` deserialization, and `extract_function_param_order` extracts exact source signature parameter order across Rust, Zig, C, C++, Python, and TypeScript so ABI register mapping never swaps arguments.
3. **Auto-Synthesized Source Verifier Contract Harnesses (`vacuity_ast.rs`, `c_cpp_esbmc.rs`, `python_monty.rs`, `rust_verus.rs`):**
   - Pure `no_std` predicate emitters (`expr_to_c_or_rust`, `expr_to_python`) lower `.spec.toml` `requires`/`ensures` predicates into automatically generated ESBMC (`__ESBMC_assume`/`__ESBMC_assert`), CrossHair/Monty (`@icontract.require`/`@icontract.ensure`), Kani (`#[kani::proof]` + `kani::any`/`kani::assume`/`assert!`), and Verus (`verus!` wrapper) harnesses.
4. **Multi-File `CPW1` Bundling & Extended `RT-03` Guard (`cmd_build.rs`, `bundle_guard.rs`):**
   - `build_daemon_bundle` serializes complete multi-file source closures with relative POSIX paths for remote `CPW1` `SubmitBuildJob` builds.
   - `bundle_guard` blocks `build.zig` process execution (`addSystemCommand`, `std.process.Child`, `std.ChildProcess`, absolute/parent `@embedFile`) with `RT03_ZIG_BUILD_EXEC` and forbids `Makefile`/`GNUmakefile`/`CMakeLists.txt`/`configure` with `RT03_EXTERNAL_BUILD_SCRIPT`.
5. **CLI Wiring for `manual_fallback` (`cmd_verify.rs`, `main.rs`):**
   - `cellproof verify --allow-partial [--residuals <path>] [--manual-lean <path>]` invokes `manual_fallback::verify_with_manual_fallback` on `SubsetRefused` results, verifying 1-to-1 residual span coverage and clean-kernel Lean 4 `leanchecker` replay before writing an honest `PartialVerified` receipt.
6. **Hardened Concurrent `CPW1` Daemon (`daemon.rs`, `runner/mod.rs`, `runner/local.rs`):**
   - Refuses startup (exit code `2`) unless `--worker-key` or `CELLPROOF_WORKER_KEY` is provided (or `--dev-insecure-key` is explicitly passed for local dev).
   - Serves concurrent TCP connections with an 8-worker concurrency cap (`Arc<(Mutex<usize>, Condvar)>`).
   - Wires `CancelVerifyJob` through `ActiveJobRegistry` and `RunnerLimits.cancel_token` (`CancelToken`) so active subprocesses are killed immediately (`RunStatus::Cancelled` -> `VerifyVerdict::Cancelled`).

---

## 8. v0.4.0 Phase-2 Zero-Z3 Built-in `QF_BV` CDCL Solver & Advanced `B2` Verifier

1. **Pure Safe-Rust `cellproof-qfbv-cdcl` (`crates/cellproof-engine/src/qfbv_solver.rs`):**
   - Zero external C/C++ FFI or SAT crate dependencies (`#![forbid(unsafe_code)]`).
   - `CdclSolver`: 2-watched literals, 1-UIP conflict clause learning with LBD, VSIDS binary max-heap with phase saving, Luby restarts, periodic learnt-clause DB reduction, conflict budget (`40_000`), wall-clock timeout, and cooperative `CancelToken`.
   - `BvSolver`: structurally hashed AIG/Tseitin bit-blaster over arbitrary-width `Bv` vectors (`add/sub/mul/udiv/urem/sdiv/srem`, barrel shifts, signed/unsigned comparisons, `ite`, zero/sign-extend, extract/concat).
   - Automatically proves `B2` binary contracts at **`V3` (`binary_equiv`)** and powers universal `WeakSpec` (`mutation_sanity.rs`) and non-vacuity (`vacuity_smt.rs`, using 68-bit widened signed integers to avoid 64-bit modular wraparound) whenever `z3` is not installed.
2. **RISC-V 64 (`RV64IMAC` / `Riscv64Lp64`), Bounded Loops, `CALL` Inlining, & `QF_ABV` Memory (`binary.rs`, `binary_verify.rs`):**
   - Added `no_std` `extract_binary_function_by_addr` in `cellproof-core/src/binary.rs` (plus 2-byte `RVC` alignment for `BinaryArch::Riscv64`).
   - Replaced string-tree symbolic execution with hash-consed `SymDag` (`SymBv(u32)` / `SymBool(u32)`), emitting linear `(define-fun __bvN ...)` SMT-LIB2 for `z3 -in` and direct DAG bit-blasting for `BvSolver`.
   - Added `decode_riscv64_ops` (`RV64IM` 32-bit + `RVC` 16-bit compressed instructions), bounded loop unrolling (`MAX_LOOP_UNROLL = 16`) with sound unwinding assertions (`requires && (unwind_fail || !ensures)`), intra-binary `CALL`/`BL`/`JAL` & tail-call inlining (`MAX_CALL_DEPTH = 4`), and byte-addressed `SymMemory` (`QF_ABV` store-load forwarding across `x86_64`, `aarch64`, and `riscv64`).

---

## 9. v0.5.0 Phase-3 `CPRF` v2 Ed25519 PCE, Zero-LLVM Toolchain Pack Manager & Auto-CEGIS SDK

1. **Ed25519-Signed `CPRF` v2 Proof-Carrying Executables (`crates/cellproof-core/src/pce.rs`):**
   - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`; compiles on bare-metal `riscv64gc-unknown-none-elf` both with `--no-default-features` (0 deps structural codec) and `--no-default-features --features signing` (`ed25519-dalek` + `sha2`).
   - 192-byte `PceNoteV2` binds `assurance_level`, flags (`FLAG_SIGNED_ED25519 = 0x0008`), `proved_count`/`total_count`, `receipt_sha256`, `spec_sha256_prefix`, canonical `code_image_sha256`, `signer_pubkey`, and Ed25519 `signature` over `CELLPROOF-PCE-V2\0 || payload[0..128]`.
   - `compute_executable_image_digest` hashes loadable `PT_LOAD` (masking only non-loadable ELF header `e_shoff`/`e_shnum` when `PT_LOAD[0]` starts at offset 0), `PT_GNU_STACK`/`PT_GNU_RELRO`, and `SHF_ALLOC` non-NOBITS sections on ELF64, non-`.cprf*` sections + headers on PE32+, and non-`__cellproof*` sections + headers on Mach-O 64.
   - CellOS Loader exec gate `verify_pce_at_exec` enforces trusted pubkey membership, Ed25519 signature validity, live `code_image_sha256` match, `allow_partial`, and `min_assurance`.
2. **Portable Zero-LLVM Toolchain Pack Manager (`crates/cellproof-engine/src/toolchain_pack.rs`):**
   - Supports `--profile zero-llvm|verifiers|all`, `--dry-run`, air-gapped `--bundle <tar.gz|dir>`, TLS-only `--url https://...` (requiring `--sha256`), and `--cellos-system` (`/system/toolchains`).
   - Enforces `RT-03` pre-extract `audit_tar_listing` (blocks `..`, absolute paths, backslashes, NUL) and recursive symlink refusal before writing `toolchain-pack.toml`, `env.sh`, and `env.ps1`.
3. **Auto-CEGIS SDK & CLI (`crates/cellproof-engine/src/cegis.rs`, `crates/cellproof-cli/src/cmd_cegis.rs`):**
   - Emits `CegisFeedbackPacket` JSON for Haily, Omy, CellOS, Claude Code, OpenCode, and custom `CegisSynthesizer` plugins (`CommandCegisSynthesizer`, `RunnerBoundSynthesizer`, `ClosureCegisSynthesizer`).
   - `run_cegis_loop` enforces instant Layer-1 Anti-Cheat & Verifiable Subset gates before every FastNative compile + `B2` (`cellproof-qfbv-cdcl` `V3`) pass, accumulates counterexamples, emits a `ProofReceipt` upon convergence, and rolls back original source on exhaustion.

---

## 10. v0.6.0 Phase-4 Built-in Source Symbolic Verifier (`V2`), `CellProofRiscv64` (`V4`), & Incremental `cellproof check`

1. **Multi-Language Offline Source Symbolic Verifier (`crates/cellproof-engine/src/source_qfbv.rs`):**
   - Pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 external deps) AST lexer/parser and path-sensitive symbolic executor backed by `qfbv_solver::BvSolver` (`cellproof-qfbv-cdcl`) across **Rust**, **Zig**, **C**, **C++**, **Python (`Monty`)**, and **TypeScript (`ts_pure`)**.
   - Models fixed-width two's-complement arithmetic (with checked overflow traps on Rust, Zig, and signed C/C++, modular wrapping on `.wrapping_*`, Zig `+%/-%/*%`, and unsigned C/C++), Python floor-division `//`/`%`, widened 68-bit signed `int`/`bigint` with 66-bit envelope overflow fail-closed checks and `SafeInt53` bounds, bounded `while`/`for` loop unrolling with sound unwinding assertions, and intra-file pure helper calls (`MAX_SOURCE_CALL_DEPTH = 4`).
   - Wired as automatic `V2` fallback across `python_monty.rs`, `ts_pure_smt.rs`, `rust_verus.rs`, `c_cpp_esbmc.rs`, and `zig_zean.rs` (for Zig without `.zean.lean`), while preserving external provers whenever installed.
2. **Foundational `CellProofRiscv64` Lean 4 `V4` Package (`lean/cellproof-riscv64/`, `x86_elf_v4.rs`):**
   - Adds `CellProofRiscv64.IsaSubset` (RV64IMAC state with hardwired `x0 = 0`, 32-bit sign-extending `*w` semantics, LP64 callee-saved `sp`/`s0..s11` enforcement, fail-closed `.unsupported`) and `CellProofRiscv64.Lp64Abi`.
   - Adds `lift_riscv64_bytes_to_lean` (`RV64IM` + 16-bit `RVC` compressed instructions + branch PC resolution) and upgrades `lift_aarch64_bytes_to_lean` with `b`/`b.cond` branch lifting, giving `X86ElfLeanV4Adapter` full 3-architecture parity (`x86_64`, `aarch64`, `riscv64`).
3. **Multi-Function `.spec.toml` (`[[functions]]`) & Incremental `cellproof check` (`cmd_verify.rs`, `compiler.rs`, `cmd_check.rs`):**
   - Extends `SpecTomlDoc` with `[[functions]]` and `BuildAndVerifyOpts` with `extra_contracts: Vec<FunctionVerifyTarget>` so multi-function binaries/modules prove every contract and embed aggregate `proved_count`/`total_count` in `CPRF` v1/v2 notes.
   - Adds `cellproof.toml` workspace manifest (scaffolded by `cellproof init`) and `cellproof check` with Merkle-freshness incremental proof caching (`verify_receipt_freshness` + optional `CPRF` v2 PCE verification).

---

## 11. v0.7.0 Phase-5 Real-World `source_qfbv`, Automated `infer-spec`, `CPW1` Multi-Function Verify & Release CI

1. **Multi-File `source_qfbv` (`crates/cellproof-engine/src/source_qfbv.rs`):**
   - Cross-file closure function table (`parse_closure_functions`) resolves qualified (`helper::f`, `util.f`) and unqualified sibling helpers discovered by `discover_source_closure`.
   - Full `match`/`switch` lowering across Rust (`match` + `a..=b`), Zig (`switch` + `a...b`), C/C++/TS (`switch`/`case`/`default`, fail-closed on non-empty fallthrough), and Python (`match`/`case`), with non-exhaustive match safety assertions.
   - Symbolic fixed-size local arrays (`SymVal::Array`, up to `MAX_ARRAY_LEN = 64`) with McCarthy `ite` reads/writes and automatic path-guarded `0 <= idx < len` out-of-bounds safety traps.
2. **Automated Contract Mining (`crates/cellproof-engine/src/spec_infer.rs`, `crates/cellproof-cli/src/cmd_infer.rs`):**
   - `infer_specs_for_source` extracts pure function signatures & ABI parameter order via `inspect_source_functions`, mines overflow/div-by-zero/loop-safe preconditions, synthesizes exact AST or universally-verified relational postconditions, checks `WeakSpec` strength, generates concrete witnesses, and renders single- or multi-function `.spec.toml` drafts.
   - `cmd_gate.rs` blocks AI from mutating `.agents/specs/**` via `cellproof infer-spec --out`, preserving the human-only Spec-Guard boundary.
3. **`CPW1` Multi-Function Verify Parity & Release CI (`daemon.rs`, `.github/workflows/ci.yml`, `.github/workflows/release.yml`):**
   - `daemon::handle_verify_job` now resolves all `[[functions]]` entries from bundled `.spec.toml` files identically to `handle_build_job` and `cmd_verify`.
   - CI enforces bare-metal `riscv64gc-unknown-none-elf --features signing` on every push, and `release.yml` builds & `B1`-audits 5 platform binaries with `SHA256SUMS.txt` on `v*` tags.

---

## 12. v0.8.0 – v0.10.0 Phases 6–8 — Gate Hardening, Spec Language v2, `.rodata` B2, Auto-`V4`, Parallel SARIF/JUnit `check`, Watch Mode & CellOS Reference Suite

1. **P0 Gate Security Hardening (`v0.8.0`, `crates/cellproof-cli/src/cmd_gate.rs`):**
   - `evaluate_stop_gate` and `evaluate_pre_commit_gate` enforce 1-to-1 coverage of every entry locked inside signed `spec.lock` (`SpecCoverageGap` on any omitted receipt).
   - `evaluate_pre_tool_payload` lexically collapses `.` and `..` segments, recursively audits nested `MultiEdit`/`files` and `apply_patch` unified diff headers without false-positiving on plain file content, and blocks mutating shell vectors (`git checkout/restore/reset/clean/apply`, `perl`, `ln`, `tar`, `unzip`, `rsync`).
2. **Specification Language v2 (`v0.8.0`, `vacuity_ast.rs`, `qfbv_solver.rs`, `source_qfbv/`, `binary_verify/`):**
   - Extends `.spec.toml` with struct/tuple projections (`s.field`, `pair.0`, `{ rights: u64, badge: u64 }`), mutable scalar/array references (`&mut T`, `*mut T`, `&mut [T; N]`), pre-state `old(...)`, symbolic array indexing `arr[idx]` / `arr.len`, and parse-time bounded quantifiers `forall(i, lo, hi, body)` / `exists(i, lo, hi, body)` (`0 <= hi - lo <= 64`).
3. **`.rodata` / `.rdata` / `__const` PC-Relative `B2` & Word-Level `BvSolver` Optimization (`v0.8.0`):**
   - `cellproof_core::binary::extract_readonly_sections` maps immutable ELF64/PE32+/Mach-O 64 sections into `SymMemory` with write-protection traps, paired with `x86_64` RIP-relative (`X86_RIP_REG`), `aarch64` `ADR`/`ADRP`, and `riscv64` `AUIPC`.
   - `BvSolver` applies word-level algebraic simplifications (power-of-2 shift/mask fast paths) and `effective_unsigned_width` narrowing before bit-blasting `bv_mul` and `bv_udiv_urem`.
4. **Zero-Manual-Proof Auto-`V4`, Parallel `check -j` + SARIF/JUnit & Modular Submodules (`v0.9.0`):**
   - `x86_elf_v4::synthesize_auto_v4_lean_driver` (`cellproof verify --v4-auto`) synthesizes complete Lean 4 `bv_decide` theorems across `CellProofX86`, `CellProofArm64`, and `CellProofRiscv64` and verifies via `lean --trust=0` + `#print axioms` + `leanchecker`.
   - `cmd_check.rs` parallelizes independent `[[target]]` entries with `std::thread::scope` (`-j N`, deterministic ordering) and renders SARIF 2.1.0 & JUnit XML reports (`--format sarif|junit`).
   - Refactored `binary_verify/` (`mod`, `decoders`, `sim`, `tests`) and `source_qfbv/` (`mod`, `parser`, `exec`, `tests`) into cohesive submodules.
5. **CellOS Reference Verification Suite & Incremental `--watch` (`v0.10.0`):**
   - Added `examples/cellos-reference/` (4-language verified workspace with Ed25519-signed `spec.lock`) and zero-dependency Merkle-fingerprint polling in `cellproof check --watch [--poll-ms 500] [--max-cycles N]`.

---

## 13. v0.11.0 Phase-9 — Protocol Crypto Closure, MCP Confinement & Parity, Receipt Lock-Binding & CI Hardening

1. **Full-Payload `CPW1` HMAC-SHA256 Authentication (`crates/cellproof-core/src/wire.rs`, `daemon.rs`, `daemon_client.rs`, `cmd_build.rs`):**
   - Added `#![no_std]` full-payload `sign_worker_hmac` / `verify_worker_hmac` on `VerifyJobReply` (`CPW1-VERIFY-REPLY-V2\0`) and `BuildJobReply` (`CPW1-BUILD-REPLY-V2\0`) while preserving frozen wire layouts.
   - `Cpw1Client` enforces reply `job_id`, constant-time HMAC verification (`--worker-key` / `CELLPROOF_WORKER_KEY`), and `artifact_bytes` SHA-256 integrity; `daemon` validates `source_bundle_sha256` and propagates `"strict_spec"` from `CPW1` JSON bundles.
2. **`cellproof receipt --lock` Spec-Binding (`crates/cellproof-cli/src/cmd_receipt.rs`):**
   - Rejects unpinned JSON `ProofReceipt`s and stale/rotated `CPRF` v1/v2 PCE binaries with `UnpinnedSpec` whenever their spec digest/path is absent from the active signed `spec.lock`.
3. **Host-Pinned MCP Workspace Confinement & 8-Tool Parity (`crates/cellproof-cli/src/mcp.rs`):**
   - Added `resolve_confined_path` (lexical traversal/absolute refusal + canonical symlink escape check), expanded forbidden override blocking, and exposed 8 host-pinned read/verify/diagnose tools (`proof_scan`, `proof_verify`, `proof_check_receipt`, `proof_explain_spec`, `proof_check`, `proof_cegis_diagnose`, `proof_infer_spec`, `proof_inspect_bin`).
4. **Security Threat Model & CI/Release Hardening (`docs/THREAT_MODEL.md`, `.github/workflows/ci.yml`, `.github/workflows/release.yml`):**
   - Authored `docs/THREAT_MODEL.md`, replaced retired `macos-13` with `macos-14` cross-build + host `inspect-bin` audit in `release.yml`, and added `examples/cellos-reference` dogfood checks plus a `lean-v4` `lake build` CI job for `CellProofX86`, `CellProofArm64`, and `CellProofRiscv64`.

---

## 14. v0.12.0 Phase-10 — Incremental CDCL, `Option`/`Result`/Enum Verification, Lean V4 & `--v4-auto` Parity, and Tri-Arch Differential Fuzzing

1. **Incremental Assumption-Based CDCL & Multi-Query Reuse (`crates/cellproof-engine/src/qfbv_solver.rs`, `vacuity_smt.rs`):**
   - Implemented `CdclSolver::solve_with_assumptions` and `BvSolver::solve_with_assumptions` with level-0 `cancel_until(0)` guard in `add_clause`, retaining learnt clauses across sequential queries.
   - Rewrote `check_weak_spec_qfbv` to reuse one `BvSolver` across all candidate constants (including `Option`/`Result` shapes) and added offline `explain_spec_witnesses_qfbv` blocking-clause witness enumeration.
2. **Algebraic Types & Enums (`crates/cellproof-core/src/vacuity_ast.rs`, `crates/cellproof-engine/src/source_qfbv/*`, `binary_verify/mod.rs`):**
   - Added `CompositeType::Option` and `CompositeType::Result` (`Option<T>`, `?T`, `Result<T, E>`), predicate desugaring (`Some`/`None`/`null`/`Ok`/`Err`, `.is_some()`/`.is_ok()`/`.unwrap()`/`.ok`), and offline `V2` symbolic execution for Rust `Option`/`Result`/`match`/`if let`/`?`/`.unwrap()`/`.unwrap_or()`, Zig `?T`/`null`/`orelse`/`if (opt) |v|`/.?/`.variant`, and Rust/Zig/C/C++ integer `enum`s.
   - Binary layers (`binary_verify/mod.rs`, `x86_elf_v4.rs`) fail closed on `Option`/`Result` due to unspecified `#[repr(Rust)]` ABI layouts.
3. **Lean 4 V4 Package & `--v4-auto` Parity (`lean/cellproof-{x86,arm64,riscv64}`, `crates/cellproof-engine/src/adapters/x86_elf_v4.rs`):**
   - Added `stepProgPair` and full ABI register arities across `CellProofX86` (`0..=6` SysV, `0..=4` Win64), `CellProofArm64` (`0..=8` AAPCS64 + expanded ISA: `movn`/`movk`/`mvn`/`bic`/`orn`/`eon`/`ands`/`tst`/`mul`/`udiv`/`sdiv`/`lsl`/`lsr`/`asr`/`csinc`/`csinv`/`csneg`/`cbz`/`cbnz`, width-aware `subFlags`), and `CellProofRiscv64` (`0..=8` LP64 + `auipc`).
   - Upgraded `synthesize_auto_v4_lean_driver` for 2-register immutable structs/tuples, `bool` ABI constraints, and full register arities, and fixed an AArch64 `LSRV`/`ASRV` decode mask bug (`0x7fe0_fc00` -> `0x7fe0_f000`) in `binary_verify/decoders.rs`.
4. **Deterministic Differential Fuzzing (`crates/cellproof-engine/src/diff_fuzz.rs`):**
   - Added `run_qfbv_bitblaster_differential_fuzz` (256 cases across `8/16/32/64` bits), `run_incremental_cdcl_differential_fuzz` (480 incremental vs standalone queries), and `run_tri_arch_lifter_differential_fuzz` (72 compiled `x86_64`/`aarch64`/`riscv64` binaries across `simulate_raw_machine_code`, offline `B2` `V3` proofs, mutation refutation, and Lean `V4` lifting).

---

## Phase 11 (`v0.13.0`) — Pre-1.0 Hardening, Independent RUP Checker, Key Governance & Modularization

1. **Fat/Universal Mach-O All-Slice Hashing & Hardening:**
   - `cellproof_core::pce::compute_executable_image_digest` hashes all slices under `"CELLPROOF-FATMACHO64-IMG-V2\0"` and rejects overlapping or non-Mach-O64 slices; `cellproof_core::binary::inspect_binary_for_arch` intersects hardening flags and unites banned imports across all slices.
2. **Unified 68-Bit Signed Contract Semantics & `wrap64`/`wrapping_*` Builtins:**
   - Layer `B2` (`binary_verify/smt.rs`) widens fixed-width parameters and return values into 68-bit signed two's-complement math (matching `vacuity_ast` and `source_qfbv`), refuting unguarded 64-bit overflows while offering explicit `wrap64`, `wrapping_add`, `wrapping_sub`, and `wrapping_mul`.
3. **Independent `#![no_std]` RUP UNSAT Proof Checker (`cellproof_core::rup`):**
   - `CdclSolver` records raw clauses and 1-UIP learnt clauses; `verify_rup_unsat` independently re-verifies every `Unsat` via 0-dep 2-watched-literal BCP before `V2` (`source_qfbv`) or `V3` (`binary_verify`) is granted (`cellproof-qfbv-cdcl+rup`).
4. **Key Revocation List (`.cellproof/revoked.pub`) & Multi-Maintainer `M-of-N` Co-Signing:**
   - `SignedSpecLock::cosigs_ed25519` (`# cosig_ed25519:`), `KeyPolicy`, `verify_ed25519_policy`, `verify_pce_at_exec_with_revocation`, `lock-spec --cosign`, `verify-lock --threshold/--revoked`, `verify-bin --revoked`, and `cellproof revoke-key`.
5. **Modular Codebase, `cellproof doctor`, MSRV `1.89` & `SPECIFICATION_V1`:**
   - Clean splits of `cli_tests.rs`, `binary/{mod,elf64,pe64,macho64}.rs`, `adapters/lean_v4/{mod,lifters,auto_driver}.rs` (with `x86_elf_v4.rs` re-export), and `binary_verify/{mod,sym_dag,smt}.rs`; added `cellproof doctor`, [docs/SPECIFICATION_V1.md](SPECIFICATION_V1.md), and [CHANGELOG.md](../CHANGELOG.md).
