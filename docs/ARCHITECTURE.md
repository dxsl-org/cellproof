# CellProof Architecture Reference (`v0.25.0` — Pre-1.0 Source- & Binary-Layer Blueprint)

This document is the canonical architecture reference for **CellProof** (`v0.25.0`), superseding the
original [v0.2 architecture draft](architecture-v0.2.md). It describes the 3-tier Pure Safe-Rust
(`#![forbid(unsafe_code)]`) crate layout, verification engines, binary attestation formats,
Spec-Guard enforcement boundaries, developer tooling, and Trusted Computing Base (TCB).

---

## 1. Design Principles & Non-Negotiable Invariants

1. **Pure Safe Rust (`#![forbid(unsafe_code)]`):** Zero `unsafe` blocks and zero static C/C++ FFI
   across `cellproof-core`, `cellproof-engine`, and `cellproof`. External tools (`z3`, `lean`,
   `zig`, `rustc`, `verus`, `kani`, `esbmc`, `crosshair`, `bwrap`) are invoked strictly via
   sandboxed subprocess runners with explicit timeouts and memory limits.
2. **Zero-Dep Bare-Metal Tier-1 Core (`cellproof-core`):** Compiles cleanly on
   `riscv64gc-unknown-none-elf` with `--no-default-features` (`#![no_std]` + `alloc`, 0 external
   default dependencies) and optional `--features signing` (Ed25519 + HMAC-SHA256) so CellOS
   kernel/userspace loaders verify proofs natively without `std`.
3. **Fail-Closed Security & Soundness:** Any unmodeled language construct, unmodeled machine
   opcode, unapplied `ET_REL` relocation, ambiguous dual PCE attestation, missing public key,
   revoked signer, unpinned spec, or failed RUP proof verification fails closed and never grants
   `V1`–`V4`.
4. **Minimal TCB via Independent Checking:** The built-in CDCL SAT solver (`cellproof-qfbv-cdcl`)
   is **outside** the TCB — every `Unsat` derivation emits a `RupCertificate` independently
   verified by the `#![no_std]` 2-watched-literal RUP checker (`cellproof_core::rup`) and
   exportable as standard DIMACS CNF + DRAT text (`to_dimacs_cnf`, `to_drat_text`).

---

## 2. Three-Tier Crate Architecture

```mermaid
flowchart TD
    subgraph T1["Tier 1: cellproof-core (#![no_std] + alloc, 0 default deps)"]
        WIRE["wire.rs: CPW1 Codec + Full-Payload HMAC"]
        AC["anticheat.rs + lexer.rs + subsets/*"]
        AST["vacuity_ast.rs: Spec Language v2 AST"]
        RUP["rup.rs: 2WL RUP Checker + DIMACS/DRAT"]
        BIN["binary/{elf64,pe64,macho64,dwarf}.rs"]
        PCE["pce.rs + receipt.rs + spec_guard.rs"]
    end

    subgraph T2["Tier 2: cellproof-engine (std, 0 C/C++ FFI)"]
        QFBV["qfbv_solver.rs: CDCL + Dynamic-Width Bit-Blaster"]
        SRC["source_qfbv/*: 6-Lang V2, Slices, Structs/Impl, Loops"]
        HUNT["bug_hunt.rs + source_fuzz.rs: Zero-Spec Hunt & ASAN/UBSAN Fuzz"]
        B2["binary_verify/*: x86_64/arm64/riscv64 B1+B2 + DWARF"]
        V4["adapters/lean_v4/*: Tri-Arch V4 Auto-Driver & Lifters"]
        COMP["compiler.rs + bundle_guard.rs + toolchain_pack.rs"]
        RUN["runner/{local,wsl,container,daemon_client}.rs"]
        FUZZ["diff_fuzz.rs: 4-Harness Differential Fuzz Suite"]
    end

    subgraph T3["Tier 3: cellproof CLI (Standalone Binary)"]
        CLI["verify / build / check / hunt / fuzz"]
        GATE["gate (pre-tool/stop/pre-commit) + sandbox (bwrap/sandbox-exec)"]
        LSP["cmd_lsp.rs: Zero-Dep LSP 3.17 Stdio Server"]
        DAEMON["daemon.rs (CPW1 TCP/VirtIO) + mcp.rs (Host-Pinned)"]
    end

    T3 --> T2 --> T1
```

---

## 3. Verification Pipelines (`V1`–`V4`)

### 3.1 Layer `V1` — Fast Static Preflight & Binary Hardening (`< 5 ms`)
- **Source (`cellproof scan`):** Line-preserving lexers strip comments/strings before scanning
  anti-cheat tokens (`sorry`, `admit`, `verifier::external_body`, `unsafe`, etc.) and checking
  language-specific verifiable subsets across Rust, Zig, C, C++, Python (Monty), TypeScript, and
  Lean 4.
- **Binary (`cellproof inspect-bin`):** `#![no_std]` parsers audit ELF64, PE32+ (including
  `DataDirectory[1]` IAT import descriptors on stripped Windows binaries), and thin/Fat
  Mach-O 64 headers, symbol tables (with C, Rust legacy + RFC 2603 v0 `_R...`, C++, and Zig
  demangling), ELF64 `.rela.dyn`/`.rela.plt` GOT & PE32+ IAT targets, hardening flags
  (`NX`/`DEP`, `PIE`/`ASLR`, `RELRO`/`CFG`), banned unsafe imports, and embedded `CPRF` v1/v2
  attestations.

- **Dynamic Property Fuzzing + `ASAN`/`UBSAN` (`cellproof fuzz`, `source_fuzz.rs`, `v0.20.0`):**
  Complements static formal proving for heap-allocating (`Vec<T>`, `String`, `malloc`/`free`),
  deep-loop, or raw-pointer C/C++/Rust/Zig/Python functions using SMT-seeded boundary inputs,
  live `-fsanitize=address,undefined` (with volatile sinks & `-fno-inline`), and Rust
  `catch_unwind` + `overflow-checks=on`. Strictly capped at **`V1`** (`DynamicPassed`) or **`V0`**
  (`Counterexample`) — dynamic fuzzing NEVER grants `V2`/`V3`/`V4`.

### 3.2 Layer `V2` — Offline Source Symbolic Verification (`source_qfbv`) & Zero-Spec Bug Hunter (`bug_hunt`)
- Verifies pure source functions across all 6 languages completely offline via
  `cellproof-qfbv-cdcl+rup` (`MATH_WIDTH = 132`, exact widened `checked_mul`, C/C++ `< 32`-bit
  integer promotion to `i32`, shift-count bounds, `Option`/`Result`/`enum`, fixed-size arrays,
  **symbolic bounded slices (`&[T]`, `[]const T`, `list[T]`, `T[]`, `[T; <= N]`, subslices, `.is_empty`/`.first`/`.last`/`.get`)**,
  **local `struct` discovery + Rust `impl` methods**, **tuple destructuring**, `break`/`continue`/`loop`/`for-each`,
  standard integer/bitwise/Option/Result intrinsics, `&mut` + `old(...)`, and bounded quantifiers).
- **Zero-Spec Symbolic Bug Hunter (`cellproof hunt`, `bug_hunt.rs`, `v0.18.0`):** Walks source
  directories without any `.spec.toml`, uses parallel line-tracking (`Stmt::Line`) + per-site
  `SafetySite` attribution (including explicit `panic!`/`expect`/`unreachable!`/`todo!`/`@panic`/`abort`/`raise`/`throw`)
  and 2-stage incremental `solve_with_assumptions` + `#![no_std]` RUP verification to classify
  every function into `VerifiedSafe`, `BugFound` (exact crashing line + concrete inputs, 0% false
  positives), `UnwindInconclusive`, or `SkippedUnsupported`, with SARIF 2.1.0 export.
- **Modular Inter-Procedural Summaries (`CalleeContractSummary`):** Non-recursive sibling callees
  with specs are abstracted in `O(1)` by asserting callee `requires` at the call site and assuming
  `path ==> callee.ensures`.
- **Total-Correctness Inductive Loop Invariants (`v0.17.0`):** `while` loops annotated with
  `loop_invariant(...)` / `loop_invariant!(...)` / `invariant!(...)` (and optional explicit
  `loop_decreases(...)` / `decreases!(...)`, or verified auto-variant for comparison conditions)
  are verified inductively across **unbounded** iterations:
  1. Base case (`entry ==> inv`),
  2. Independent step havoc (`inv && cond ==> inv_after && rank_before >= 0 && rank_after < rank_before`),
  3. Independent post-loop exit havoc guarded by `!safety_fail` (`inv && !cond`).

### 3.3 Layer `V3` — Machine-Code `QF_BV`/`QF_ABV` Binary Verification & Zero-Spec Binary Bug Hunter (`binary_verify`)
- Lifts compiled `x86_64` (`SysVAmd64`, `Win64` with 32-byte home/shadow space & up to 12 ABI
  stack params), `aarch64` (`Aapcs64` including `UBFM`/`SBFM`, `MADD`/`MSUB`, `TBZ`/`TBNZ`,
  `BR`), and `riscv64` (`RV64IMAC` + `RVC`, `MULH`/`MULHSU`/`MULHU`, `Riscv64Lp64`) functions
  into a hash-consed `SymDag` with exact `FlagOp::{Sub, AddX86, AddArm64, Logic}`,
  `MulWide`/`MulHi`/`MulHiSu`, `#DE` divide traps, local `.rodata` windowing + PIC switch jump
  tables (`JmpReg`), `SymMemory` read/write bounds, per-site `BinaryTrapSite` & panic/GOT/PLT
  interception, intra-binary call inlining, modular call summaries, and top-level `Ret`
  stack/return-address checks.
- **Zero-Spec Machine-Code Binary Bug Hunter (`cellproof hunt <binary>`, `inspect-bin --hunt`,
  `binary_verify/hunt.rs`, `v0.25.0`):** Scans compiled ELF64, PE32+, and Mach-O 64 binaries
  without `.spec.toml` using 2-stage incremental `QF_BV` + `#![no_std]` RUP verification,
  pinpointing unreachable vs. triggerable panics, divides-by-zero, stack/table OOBs, and
  hardware traps with exact DWARF `.debug_line` `(file, line)` counterexamples and SARIF 2.1.0
  export.
- Solves via `z3 -in` (136-bit signed contract math) or built-in `cellproof-qfbv-cdcl+rup`
  (dynamic arbitrary-width `lower_contract_expr_dyn` up to 256 bits) and maps counterexample PCs
  back to source `(file, line)` using the `#![no_std]` DWARF v2–v5 `.debug_line` parser
  (`cellproof_core::binary::dwarf`).

### 3.4 Layer `V4` — Foundational Kernel-Checked Proofs (`CellProof{X86,Arm64,Riscv64}`)
- `cellproof verify --v4-auto` synthesizes standalone Lean 4 `bv_decide` theorems directly from
  `.spec.toml` + compiled binary (exact `BitVec 132` contract math, sub-64 ABI input guards,
  1–2 register structs, stack/rodata/ADDS/SUBS parity across `x86_64`, `aarch64`, and `riscv64`)
  and verifies them with `lean --trust=0`, `#print axioms`, and `leanchecker`.

---

## 4. Dual-Mode Cross-Compilation & Offload (`compiler.rs`, `CPW1`)

- **`--mode fast-native` (Zero-LLVM Tier-2):** Prioritizes `zig -fno-llvm`, `rustc-clif` /
  `cargo-clif` + `wild`/`zig-ld`, `tcc`, and `cproc`+`qbe` (fail-closed under `--strict-zero-llvm`).
- **`--mode max-opt` (Tier-3 Release):** Uses full optimizing compilers locally or offloads
  multi-file bundles over `CPW1` (TCP or CellOS VirtIO `--watch-dir`) with full-payload
  `HMAC-SHA256` authentication (`CPW1-VERIFY-REPLY-V2\0` / `CPW1-BUILD-REPLY-V2\0`).
- **Container & Supply-Chain Safety:** Structured-TOML `RT-03` `bundle_guard` blocks build scripts
  and `proc-macro` crates prior to build/verify; `compile_single_target` places scratch/Cargo
  `--target-dir` inside `out_dir` and `ContainerRunner` maps both CLI arguments and environment
  paths (`ZIG_*_CACHE_DIR`, `CARGO_TARGET_*_LINKER`) into `/work`.

---

## 5. Developer Workflow & Spec-Guard Ecosystem (`v0.17.0`)

- **Spec-Guard Enforcement Stack:**
  - Cryptographic `spec.lock` (`Ed25519` + `M-of-N` quorum co-signing + OpenSSH/FIDO2 + KRL
    `.cellproof/revoked.pub`),
  - Rust-native `cellproof gate pre-tool|stop|pre-commit` hooks (1-to-1 lock coverage, lexical +
    symlink path canonicalization, fail-closed JSON/diff parsing),
  - OS-level `cellproof sandbox` (`bwrap` on Linux, `sandbox-exec` on macOS, plus pre/post SHA-256
    manifest attestation).
- **Incremental Monorepo & CI Acceleration (`cellproof check`):**
  - Parallel target execution (`-j N`) with deterministic output, SARIF 2.1.0 & JUnit XML export,
    and `--watch` mode.
  - `--changed [--base <rev>]`: intersects git working-tree/base diffs against transitive
    `discover_source_closure` + spec dependencies (failing closed on trust-root edits or missing
    receipts).
  - `--cache-dir <dir>` / `CELLPROOF_CACHE_DIR`: shared content-addressed proof cache keyed by
    `CELLPROOF-PROOF-CACHE-V1\0` (always re-validating `ProofReceipt` invariants & live workspace
    Merkle freshness before accepting a cache hit).
- **Zero-Dep Language Server (`cellproof lsp`):** Stdio LSP 3.17 server (`Content-Length` framed,
  bounded payloads) providing instant `< 1 ms` `publishDiagnostics` (anti-cheat, subset, `.spec.toml`
  syntax, vacuity/WeakSpec, lock drift) and Markdown `textDocument/hover` contract/receipt cards.
- **Host-Pinned MCP (`--features mcp`):** Optional 9-tool read/verify/diagnose/hunt stdio adapter
  (including path-confined read-only `proof_hunt`) with strict `--project-root`, `--lock`,
  `--pubkey`, `--revoked`, `--threshold`, and `--strict-spec` pinning.
