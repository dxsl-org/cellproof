# Changelog

All notable changes to **CellProof** (`cellproof-core`, `cellproof-engine`, `cellproof`) are
documented in this file.

## [0.13.0] — Phase 11 (Pre-1.0 Architecture, Soundness, Governance & Modularization)

### Security & Soundness
- **P0 Fat/Universal Mach-O All-Slice Hardening & Hashing (`pce.rs`, `binary/macho64.rs`):**
  - `compute_executable_image_digest` now hashes **every** slice in `0xCAFEBABE` Fat Mach-O containers under domain `"CELLPROOF-FATMACHO64-IMG-V2\0"`, rejecting non-Mach-O64, out-of-bounds, and overlapping slices (`MalformedMachO`).
  - `inspect_binary_for_arch` intersects security hardening (`nx_or_dep`, `pie_or_aslr`, `relro_or_cfg`) and unites `banned_imports` across all Fat slices; `extract_binary_function_for_arch` selects the exact requested `BinaryArch` slice.
- **Unified 68-Bit Signed Mathematical Contract Semantics & Modular Builtins (`vacuity_ast.rs`, `qfbv_solver.rs`, `source_qfbv`, `binary_verify/smt.rs`):**
  - Layer `B2` (`contract_expr_to_qfbv` SMT-LIB2 `#x{:017x}` & `lower_contract_expr_to_bv_solver` `BvSolver`) now evaluates contract predicates in 68-bit signed two's-complement mathematical integers — matching `vacuity_ast` and `source_qfbv` — soundly refuting unguarded 64-bit hardware overflows (`result == a + b`).
  - Added explicit modular wraparound builtins `wrap64(x)`, `wrapping_add(a, b)`, `wrapping_sub(a, b)`, and `wrapping_mul(a, b)` across all evaluators.
- **Independent `#![no_std]` RUP UNSAT Proof Checker (`cellproof_core::rup`, `cellproof-qfbv-cdcl+rup`):**
  - Added a 0-dependency 2-watched-literal RUP proof verifier in `cellproof-core` (`verify_rup_unsat`, `rup_certificate_sha256_hex`) removing the CDCL SAT solver from the TCB.
  - Wired fail-closed RUP verification into `CdclSolver`/`BvSolver`, `source_qfbv` (`V2`), `binary_verify` (`V3`), and `diff_fuzz` (all 480+ incremental CDCL & QF_BV fuzz cases).

### Governance & Key Lifecycle
- **Key Revocation List (`.cellproof/revoked.pub`) & Multi-Maintainer `M-of-N` Quorum Co-Signing (`spec_guard.rs`, `pce.rs`, `cmd_lock.rs`, `cmd_binary.rs`, `cmd_check.rs`, `cmd_gate.rs`, `cmd_receipt.rs`):**
  - Added `SignedSpecLock::cosigs_ed25519` (`# cosig_ed25519: <pk>:<sig>`), `add_ed25519_cosig`, `KeyPolicy`, `verify_ed25519_policy` (`RevokedSigner`, `InsufficientSignatures`), and `parse_pubkey_list`.
  - Added `verify_pce_at_exec_with_revocation` (`RevokedPceSigner`, revocation always overrides trust).
  - Added CLI support for `lock-spec --cosign`, `verify-lock --threshold <M> --revoked <file>`, `verify-bin --revoked <file>`, `cellproof revoke-key`, `[workspace] threshold` / `revoked` in `cellproof.toml`, and `cellproof revoke-key` blocking in `gate pre-tool`.

### Modularization, Diagnostics & Pre-1.0 Polish
- **Modular Codebase Splits (100% Public Path Compatibility):**
  - Extracted `crates/cellproof-cli/src/cli_tests.rs` from `main.rs`.
  - Split `crates/cellproof-core/src/binary.rs` into `binary/{mod,elf64,pe64,macho64}.rs`.
  - Split `crates/cellproof-engine/src/adapters/x86_elf_v4.rs` into `adapters/lean_v4/{mod,lifters,auto_driver}.rs` with backward-compatible re-export shim in `x86_elf_v4.rs`.
  - Split `crates/cellproof-engine/src/binary_verify/mod.rs` into `{mod,sym_dag,smt}.rs`.
- **Workspace Diagnostics:** Added `cellproof doctor [--root <dir>] [--json]`.
- **MSRV & Canonical Spec:** Pinned `rust-version = "1.89"`, added [docs/SPECIFICATION_V1.md](docs/SPECIFICATION_V1.md) with golden compatibility vectors in `cellproof-core`, and added this `CHANGELOG.md`.

## [0.12.1] — CI & Cross-Platform Release Hotfix
- Fixed Lean `v4.37.1` type inference in `CellProofRiscv64/IsaSubset.lean` (`zextW`) and linter warnings in `CellProofArm64/IsaSubset.lean`.
- Added `.gitattributes` (`* text=auto eol=lf`), Windows MSVC/SDK environment allowlisting in `LocalSandboxedRunner`, and `gcc` / cross-arch MSVC fixes in `compiler.rs`.
- Migrated Darwin CI/Release builds onto `ubuntu-latest` + `cargo-zigbuild` + `inspect-bin` and added `ubuntu-24.04-arm` cross-host CI.

## [0.12.0] — Phase 10 (Incremental CDCL, `Option`/`Result`/Enum, Lean V4 Parity & Tri-Arch Diff Fuzzing)
- Incremental `CdclSolver::solve_with_assumptions` & `BvSolver::solve_with_assumptions` + offline `explain-spec` witness enumeration.
- Spec Language v2 `Option<T>`, `?T`, `Result<T, E>`, and integer `enum` support in `source_qfbv` (`V2`).
- Lean 4 V4 `stepProgPair` + full ABI arities (`runSysV0..6`, `runWin64_0..4`, `runAapcs0..8`, `runLp64_0..8`) and expanded `CellProofArm64`/`CellProofRiscv64` ISAs.
- Deterministic 3-harness differential fuzz suite (`diff_fuzz.rs`).

## [0.11.0] — Phase 9 (Full-Payload `CPW1` HMAC, MCP Confinement, Receipt Lock-Binding & Threat Model)
- Full-payload `CPW1` reply HMAC-SHA256 authentication (`CPW1-VERIFY-REPLY-V2\0` / `CPW1-BUILD-REPLY-V2\0`) and `Cpw1Client` verification.
- `cellproof receipt --lock` active `spec.lock` pinning (`UnpinnedSpec`).
- Two-layer lexical + canonical symlink confinement and 8-tool parity in host-pinned MCP server (`--features mcp`).
- Published `docs/THREAT_MODEL.md`.

## [0.10.0] — Phase 8 (CellOS Reference Suite & Continuous Watch Mode)
- Added 4-language `examples/cellos-reference/` workspace (`cspace.rs`, `charge_journal.c`, `frame_guard.zig`, `policy_monty.py`) with Ed25519-signed `spec.lock`.
- Added `cellproof check --watch [--poll-ms] [--max-cycles]`.

## [0.9.0] — Phase 7 (`--v4-auto`, Parallel `check -j`, SARIF/JUnit & Submodule Splits)
- Zero-Manual-Proof `--v4-auto` Lean 4 `bv_decide` driver synthesis across `x86_64`, `aarch64`, and `riscv64`.
- Parallel `cellproof check -j <N>` with SARIF 2.1.0 and JUnit XML reporting.

## [0.8.0] — Phase 6 (Hardened Gates, Spec Language v2, `.rodata` B2 & Word-Level Narrowing)
- 1-to-1 `spec.lock` coverage in `gate stop` & `pre-commit`, lexical traversal & `apply_patch` scanning in `gate pre-tool`.
- Spec Language v2 structs/tuples, `&mut`/`*mut`/`old()`, fixed arrays, and bounded quantifiers (`forall`/`exists`).
- `.rodata`/`.rdata`/`__const` PC-relative `B2` lifting and word-level narrowing in `qfbv_solver.rs`.

## [0.7.0] — Phase 5 (Cross-File `source_qfbv`, `match`/`switch`, `QF_ABV` Arrays & `infer-spec`)
- Cross-file helper inlining, `match`/`switch`, and bounds-checked symbolic arrays in `source_qfbv`.
- Added `cellproof infer-spec` draft contract mining and 5-target release CI.

## [0.6.0] — Phase 4 (Offline 6-Language `source_qfbv`, `CellProofRiscv64` & `cellproof check`)
- Embedded Zero-Prover `V2` source symbolic verifier across Rust, Zig, C, C++, Python, and TypeScript.
- Added `lean/cellproof-riscv64` (`RV64IMAC`), multi-function `[[functions]]` specs, and incremental `cellproof check`.

## [0.5.0] — Phase 3 (`CPRF` v2 Ed25519 PCE, Zero-LLVM Toolchain Pack & Auto-CEGIS)
- Added 192-byte Ed25519-signed `CPRF` v2 Proof-Carrying Executables (`sign-bin`, `verify-bin`, `verify_pce_at_exec`).
- Added portable Zero-LLVM `toolchain pack`/`install` and `cegis diagnose`/`run`.

## [0.4.0] — Phase 2 (Zero-Z3 `cellproof-qfbv-cdcl`, `RV64IMAC` Lifter, Loops, Calls & `QF_ABV`)
- Embedded Pure Safe-Rust CDCL SAT solver + AIG/Tseitin `QF_BV` bit-blaster for offline `V3` binary proofs.
- Added RISC-V 64 (`RV64IMAC`) decoding, bounded loop unrolling, intra-binary call inlining, and symbolic stack/array memory.

## [0.3.0] — Phase 1 (Merkle Source Closure, ABI Param Order, Multi-File `CPW1` & Concurrent Daemon)
- Multi-file Merkle source closure, ABI-ordered contract harnesses, `RT-03` `bundle_guard` hardening, manual `--allow-partial` Lean fallback, and concurrent `CPW1` daemon with job cancellation.

## [0.1.0] – [0.2.0] — Initial 3-Tier Release
- Tier-1 `#![no_std]` `cellproof-core`, Tier-2 `cellproof-engine`, Tier-3 `cellproof-cli`, `CPW1` daemon, multi-format `ELF64`/`PE32+`/`Mach-O 64` inspection, `B1`/`B2`/`V4` verification, hybrid cross-compilation, and universal AI agent Spec-Guard hooks.
