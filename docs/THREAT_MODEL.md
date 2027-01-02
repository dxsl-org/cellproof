# CellProof Security & Soundness Threat Model (`v0.24.0`)

This document defines CellProof's trust boundaries, attacker models, cryptographic invariants,
and Trusted Computing Base (TCB) across all three tiers (`cellproof-core`, `cellproof-engine`,
and `cellproof-cli`) plus the foundational Lean 4 `V4` packages (`CellProofX86`,
`CellProofArm64`, `CellProofRiscv64`).

---

## 1. Actors & Trust Boundaries

| Actor | Trust Level | Permitted Actions | Forbidden Actions (Enforced Fail-Closed) |
|---|---|---|---|
| **Human Maintainer** | Trusted | Author & review `.spec.toml`, hold passphrase-encrypted Ed25519 / SSH-FIDO2 signing key, run `lock-spec --sign` and `sign-bin`. | Never shares private key inside workspace or agent context. |
| **AI Coding Agent** (Haily, Omy, Claude, OpenCode, Cursor, Codex, Antigravity) | **Untrusted** | Edit implementation source files, invoke read-only verification/diagnosis (`scan`, `verify`, `check`, `infer-spec --json`, `cegis diagnose`). | Mutating `.agents/specs/**`, `.cellproof/**`, `.git/hooks/**`, agent hook configs, inserting proof-bypass tokens, or escaping `--project-root` over MCP. |
| **Remote `CPW1` Worker Daemon** | Semi-Trusted / Network-Exposed | Compile & verify untrusted source bundles inside isolated tempdirs after `RT-03` auditing. | Executing build scripts (`build.rs`, `build.zig` exec, `Makefile`), tampering replies in transit without the shared HMAC key, or weakening `strict_spec`. |
| **OS Loader / Exec Gate** (CellOS / Host) | Trusted Enforcement Point | Execute binaries only after verifying Ed25519 `CPRF` v2 PCE signature, `code_image_sha256`, minimum assurance level, and `spec.lock` pinning. | Admitting unsigned, tampered, or `PartialVerified` binaries when `--allow-partial` is not explicitly set. |

---

## 2. Spec-Guard & `SignedSpecLock` Invariants

- **Human-Only Specification Pinning & `M-of-N` Quorum (`v0.13.0`):** `.agents/specs/spec.lock` is
  signed offline by one or more human maintainers via Ed25519 (`Argon2id` + `AES-256-GCM`
  encrypted key, zeroized after unlock, with `# cosig_ed25519:` multi-maintainer co-signing) or
  OpenSSH/FIDO2 (`ssh-keygen -Y sign -n cellproof-spec-lock`) and verified against the committed
  multi-key `.cellproof/maintainer.pub` and Key Revocation List `.cellproof/revoked.pub`
  (revocation always overrides trust; `RevokedSigner` / `InsufficientSignatures`).
- **OS-Level Spec-Guard Sandbox (`cellproof sandbox`, `v0.16.0`):** Wraps untrusted agent commands
  in Linux `bwrap` (`--ro-bind`) or macOS `sandbox-exec` (`deny file-write*`) over all protected
  trust-root paths (`.agents/specs`, `.agents/hooks`, `.cellproof`, `cellproof.toml`,
  `.git/hooks`, `.git/config`, `.claude`, `.cursor`, `.omy`, `.opencode`), fails closed under
  `--strict`, and performs mandatory pre/post SHA-256 manifest + `spec.lock` attestation.
- **Rust-Native `PreToolUse` Gate (`cellproof gate pre-tool`):** Lexically collapses `.` and `..`
  segments, resolves symlink targets, fails closed on malformed JSON, recursively inspects nested
  `MultiEdit`/`files` and `apply_patch` unified diff headers, and blocks mutations to
  `cellproof.toml`, `.agents/hooks`, `.git/config`, and all protected trust-root paths.
- **1-to-1 Lock Coverage (`cellproof gate stop` & `pre-commit`):** Every spec entry pinned in
  signed `spec.lock` MUST have a fresh `ProofReceipt` meeting `--require` (`SpecCoverageGap` on
  any missing or stale receipt).
- **Receipt & PCE Lock-Binding (`cellproof receipt --lock`):** When `--lock <spec.lock>` is
  supplied, `cellproof receipt` verifies not only `spec.lock`'s signature and live disk hashes,
  but also that the target JSON `ProofReceipt` (`spec_path` + `spec_sha256`) or binary `CPRF`
  v1/v2 attestation (`spec_sha256_prefix`) is pinned in the active `spec.lock` (`UnpinnedSpec` on
  unpinned or rotated/retired specs).

---

## 3. `CPW1` Wire Protocol & Remote Daemon Channel Security

- **Frozen Bounded Framing (`cellproof-core::wire`, `#![no_std]`):** Strict header magic,
  version, known-flags, and length ceilings (`2 MiB` source bundle, `16 MiB` compiled artifact)
  are checked before allocation.
- **Full-Payload HMAC-SHA256 Authentication (`v0.11.0`):**
  - `VerifyJobReply::sign_worker_hmac` / `verify_worker_hmac` (`CPW1-VERIFY-REPLY-V2\0`)
    authenticates every field: `job_id`, `verdict`, `assurance`, counts, `elapsed_ms`,
    `proof_note`, length-prefixed `summary`, `counterexample`, and every `ObligationStatusRecord`.
  - `BuildJobReply::sign_worker_hmac` / `verify_worker_hmac` (`CPW1-BUILD-REPLY-V2\0`)
    authenticates `job_id`, `verdict`, `assurance`, counts, `elapsed_ms`, `artifact_sha256`,
    `proof_note`, length-prefixed `artifact_name`, `summary`, and raw `artifact_bytes`.
  - `Cpw1Client` verifies reply `job_id`, constant-time HMAC tag (when configured via
    `--worker-key` / `CELLPROOF_WORKER_KEY`), and `sha256(artifact_bytes) == artifact_sha256`.
- **Request Bundle Integrity & `RT-03` Guard:** When `source_bundle_sha256 != 0`, the daemon
  verifies the bundle SHA-256 before extraction; `audit_bundle_entries` blocks `..`/absolute
  paths, symlinks, `build.rs`, `proc-macro` crates, `build.zig` process execution, and external
  `Makefile`/`CMakeLists.txt`/`configure` scripts prior to writing a single byte to disk.
- **Mandatory Worker Key:** `cellproof daemon` refuses startup (exit code `2`) unless
  `--worker-key`, `CELLPROOF_WORKER_KEY`, or explicit `--dev-insecure-key` is supplied.

---

## 4. `CPRF` v2 Ed25519 Proof-Carrying Executables (PCE)

- **Code-Image Binding (`cellproof-core::pce`, `#![no_std]`):** The 192-byte Ed25519-signed
  `PceNoteV2` (`CELLPROOF-PCE-V2\0`) binds `assurance_level`, flags, counts, `receipt_sha256`,
  `spec_sha256_prefix`, and canonical `code_image_sha256` covering executable/loadable segments
  and security headers across ELF64, PE32+, thin Mach-O 64, and **all slices** of Fat/Universal
  Mach-O (`CELLPROOF-FATMACHO64-IMG-V2\0`, rejecting overlapping or non-Mach-O64 slices).
- **Fail-Closed Loader Exec Gate (`verify_pce_at_exec_with_revocation`):** Rejects 1-byte
  code/header tampering (`CodeImageTampered`), revoked signers (`RevokedPceSigner`), forged
  signatures (`InvalidPceSignature`), untrusted signers (`UntrustedPceSigner`), note transplants
  across binaries, and unapproved `PartialVerified` attestations.

---

## 5. Host-Pinned MCP Server Confinement (`--features mcp`)

- **Immutable Host Policy:** `--project-root`, `--lock`, `--pubkey`, and `--strict-spec` are
  pinned by the host process at startup. Forbidden override keys (`allow_partial`, `pubkey`,
  `lock`, `strict_spec`, `project_root`, `root`, `out`, `out_dir`, `key`, `sign`, `watch`, etc.)
  are rejected with `SecurityRefused`.
- **Two-Layer Workspace Path Confinement (`resolve_confined_path`):**
  1. Lexically rejects empty strings, NUL bytes, absolute paths, Windows drive prefixes, and any
     `..` parent directory traversal (`PathEscape`).
  2. Canonicalizes `--project-root` and the deepest existing ancestor (plus target when present),
     refusing symlinks resolving outside `--project-root` (`SymlinkEscape`).
- **Strict Read/Verify/Diagnose/Hunt Surface:** Exposes only 9 non-signing, non-spec-mutating tools
  (`proof_scan`, `proof_verify`, `proof_check_receipt`, `proof_explain_spec`, `proof_check`,
  `proof_cegis_diagnose`, `proof_infer_spec`, `proof_inspect_bin`, `proof_hunt`), enforcing
  host-pinned `spec.lock` before `proof_check` and spec-backed `proof_inspect_bin`, and confining
  all `proof_hunt` paths via `resolve_confined_path` (capped at `MAX_MCP_SCAN_FILES = 256`).
  Dynamic execution (`cellproof fuzz`) is intentionally NOT exposed over MCP.

---

## 6. Soundness Assumptions & Trusted Computing Base (TCB)

- **Anti-Cheat & Non-Vacuity (`V1`–`V4`):** Line-preserving lexers strip comments/strings before
  scanning proof-bypass tokens; SMT/CDCL checks enforce satisfiable preconditions (`vacuity_sat`)
  and `WeakSpec` mutation sanity refuses trivial postconditions under `--strict-spec`.
- **Offline `V2` (`source_qfbv`) & `V3` (`binary_verify` + `cellproof-qfbv-cdcl+rup`):** Pure Safe
  Rust (`#![forbid(unsafe_code)]`, 0 C/C++ FFI). Unmodeled syntax, opcodes, or exceeded loop
  unrolling bounds fail closed via unwinding assertions (`requires && (unwind_fail || !ensures)`).
  Every `Unsat` derivation from `CdclSolver`/`BvSolver` is independently re-verified by the small
  0-dep `#![no_std]` RUP proof checker (`cellproof_core::rup::verify_rup_unsat`, also exportable as
  DIMACS CNF + DRAT for `drat-trim`/`cake_lpr`), removing the CDCL search engine from the TCB.
  Contract expressions across `vacuity_ast`, `source_qfbv`, `binary_verify` Layer `B2`, and Lean
  `V4` evaluate in dynamic arbitrary-width signed mathematical integers (up to 256 bits in
  `lower_contract_expr_dyn`, 132-bit `source_qfbv`, 136-bit Z3 `B2`, `BitVec 132` Lean `V4`) with
  explicit `floor_div`/`floor_mod` vs truncated `/` `%` and `wrap64`/`wrapping_*` builtins.
  Inductive `while` loops (`loop_invariant` + `loop_decreases`) enforce total correctness via
  independent step/exit havoc states so non-terminating loops cannot constrain outer parameters.
  Shared proof caches (`--cache-dir`) are treated as untrusted: every cache hit is re-verified
  against live workspace file digests and active `spec.lock` pins before acceptance. Zero-spec
  `cellproof hunt` separates `BugFound` (concrete crashing witness) from `UnwindInconclusive` and
  `SkippedUnsupported`, guaranteeing zero false positives and requiring `#![no_std]` RUP
  verification before reporting `VerifiedSafe`. Hybrid dynamic fuzzing (`cellproof fuzz` +
  `ASAN`/`UBSAN`) executes only inside isolated temporary directories after `bundle_guard`
  auditing, is strictly capped at `V1` (`DynamicPassed`) or `V0` (`Counterexample`), and NEVER
  grants `V2`+ or emits `ProofReceipt`s that satisfy `--require V2` gates. Binary layers
  (`B2` and `--v4-auto`) fail closed on `Option<T>` / `Result<T, E>` because default `#[repr(Rust)]`
  ABI layouts are unspecified (use `#[repr(C)]` 2-field structs for machine-code proofs).
- **Differential Equivalence & Soundness Verification (`v0.12.0`–`v0.17.0`, `diff_fuzz.rs`):**
  4 deterministic seeded differential fuzz harnesses continuously cross-check `BvSolver`
  bit-blasting across 8/16/32/64-bit widths, incremental `CdclSolver::solve_with_assumptions` vs
  fresh standalone solving, tri-arch (`x86_64`, `aarch64`, `riscv64` `RV64IM`+`RVC`) concrete
  simulation / offline `B2` `V3` proofs / Lean `V4` lifting, and dynamic-width contract math +
  DIMACS/DRAT round-trip RUP + hardware carry/signed-overflow/`MulWide` flags + inductive loops.
- **Foundational `V4` (`CellProofX86`, `CellProofArm64`, `CellProofRiscv64`):** Reduces the TCB
  to the Rust byte lifter (`lift_*_bytes_to_lean`, failing closed to `.unsupported`), Lean 4's
  small kernel (`lean --trust=0`), `#print axioms` auditing (`DEFAULT_ALLOWED_LEAN_AXIOMS`), and
  independent `leanchecker` replay. Entry machine state is universally quantified (`∀ s0`),
  undefined x86 shift flags are modeled via opaque `undefinedFlag`, direct writes to `rsp` fail
  closed, and ABI callee-saved register preservation is enforced at `ret`.
