# CellProof Canonical Format & Semantics Specification (`SPECIFICATION_V1`)

**Status:** Stable Pre-1.0 Candidate (introduced in CellProof `v0.13.0`, updated through `v0.21.0`, targeting `v1.0.0` freeze)  
**MSRV:** Rust `1.89` (`#![forbid(unsafe_code)]`, Tier-1 `#![no_std]` + `alloc`, 0 default deps)

This document specifies every frozen wire format, binary attestation layout, cryptographic domain
separator, specification semantics rule, and independent proof certificate format enforced by
CellProof across `cellproof-core`, `cellproof-engine`, `cellproof-cli`, and bare-metal CellOS.

---

## 1. Assurance Levels & Fail-Closed Invariants

| Code | Label | Meaning | Allowed with Residuals? |
|---:|---|---|---|
| `0` | `V0` | Unverified / Refuted (`Counterexample`, `Failed`, `Blocked`) | N/A |
| `1` | `PartialVerified` | Honest partial coverage (`0 < proved_count < total_count`, human-attested `residuals.toml`, requires explicit `--allow-partial`) | Mandatory (`has_residuals = true`) |
| `2` | `V1` | Static / boundary safety checks (`B1` hardening + concrete witnesses) or probabilistic dynamic fuzzing (`cellproof fuzz` + `ASAN`/`UBSAN`, strictly capped at `V1`) | Forbidden (`false`) |
| `3` | `V2` | Source-level mathematical verification (`source_qfbv` + RUP, Verus, Kani, ESBMC, CN, CrossHair) | Forbidden (`false`) |
| `4` | `V3` | Machine-code `QF_BV`/`QF_ABV` binary equivalence (`B2` via `z3-qfbv` or `cellproof-qfbv-cdcl+rup`) | Forbidden (`false`) |
| `5` | `V4` | Foundational kernel-checked machine-code proof (`Lean 4 --trust=0` + `#print axioms` + `leanchecker`) | Forbidden (`false`) |

**Structural Invariants:**
- Full assurance levels (`V1`..`V4`) MUST satisfy `anticheat_passed == true`, `vacuity_passed == true`, `has_residuals == false`, `total_count > 0`, and `proved_count == total_count`.
- `PartialVerified` MUST satisfy `anticheat_passed == true`, `vacuity_passed == true`, `has_residuals == true`, and `0 < proved_count < total_count`.

---

## 2. `CPW1` Binary Wire Protocol (`cellproof_core::wire`)

All multi-byte integers in `CPW1` are **little-endian**. Maximum bounds are enforced prior to
allocation (`MAX_BUNDLE_BYTES = 2 MiB`, `MAX_ARTIFACT_BYTES = 16 MiB`).

| Constant | Value |
|---|---|
| Header Magic | `b"CPW1"` (`[0x43, 0x50, 0x57, 0x31]`) |
| Protocol Version | `1u8` |
| Verify Reply HMAC Domain | `b"CPW1-VERIFY-REPLY-V2\0"` |
| Build Reply HMAC Domain | `b"CPW1-BUILD-REPLY-V2\0"` |
| Worker MAC Algorithm | `HMAC-SHA256` (32-byte `worker_sig_tag`, verified in constant time) |

- **Verify Reply MAC Coverage:** Domain separator + `job_id` + `verdict` + `assurance` + `proved_count` + `total_count` + `elapsed_ms` + `proof_note[64]` + length-prefixed `summary` + length-prefixed `counterexample` + `obligations.len()` + each `ObligationStatusRecord` (`kind`, `status`, `elapsed_ms`, length-prefixed `obligation_id`, `function`, `solver`).
- **Build Reply MAC Coverage:** Domain separator + `job_id` + `verdict` + `assurance` + `proved_count` + `total_count` + `elapsed_ms` + `artifact_sha256[32]` + `proof_note[64]` + length-prefixed `artifact_name` + length-prefixed `summary` + length-prefixed `artifact_bytes`.

---

## 3. `CPRF` Binary Proof Attestations (`cellproof_core::receipt`, `cellproof_core::pce`)

### 3.1 `CPRF` v1 Note (64 bytes, unsigned)

Embedded in ELF64 `.note.cellproof` (`SHT_NOTE`), PE32+ `.cprf`, Mach-O 64 `__cellproof`, or an
80-byte universal `CPRFTLR1` trailer (`note[64] || b"CPRFTLR1" || orig_len_u64_le`).

| Offset | Length | Field |
|---:|---:|---|
| `0..4` | 4 | Magic `b"CPRF"` |
| `4` | 1 | Version `1` |
| `5` | 1 | Assurance code (`0..=5`) |
| `6..8` | 2 | Flags `u16 LE` (bit 0: anticheat, bit 1: vacuity, bit 2: has_residuals) |
| `8..10` | 2 | `proved_count` (`u16 LE`) |
| `10..12` | 2 | `total_count` (`u16 LE`) |
| `12..16` | 4 | Reserved (`0u32`) |
| `16..48` | 32 | `receipt_sha256` |
| `48..64` | 16 | `spec_sha256_prefix` (first 16 bytes of spec SHA-256) |

### 3.2 `CPRF` v2 Ed25519 Proof-Carrying Executable (192 bytes, signed)

Embedded in ELF64 `.note.cellproof.v2` (`SHT_NOTE`), thin PE32+ `.cprfv2`, thin Mach-O 64
`__cellproof_v2`, or a 208-byte `CPRFSIG2` trailer (`note[192] || b"CPRFSIG2" || orig_len_u64_le`).
Fat/Universal Mach-O (`0xCAFEBABE`) binaries MUST use the `CPRFSIG2` trailer.

| Offset | Length | Field |
|---:|---:|---|
| `0..64` | 64 | Identical header/hashes to `CPRF` v1 except version = `2` and flags bit 3 (`0x0008`, `FLAG_SIGNED_ED25519`) set |
| `64..96` | 32 | `code_image_sha256` |
| `96..128` | 32 | `signer_pubkey` (32-byte Ed25519 verifying key) |
| `128..192` | 64 | Ed25519 `signature` over `b"CELLPROOF-PCE-V2\0" || payload[0..128]` |

**Canonical `code_image_sha256` Domains (`v0.14.0` hardened):**
- **Dual-Attestation Rejection:** Any binary containing both a `CPRFSIG2` trailer and a conflicting embedded `CPRF` v2 section/note fails closed (`AmbiguousPceAttestation`).
- **ELF64:** `b"CELLPROOF-ELF64-IMG-V2\0"` + `e_type`, `e_machine`, `e_entry`, `PT_LOAD`/`PT_GNU_STACK`/`PT_GNU_RELRO` headers and loadable bytes (masking only `e_shoff`/`e_shnum` in `PT_LOAD[0]`), plus all `SHF_ALLOC` non-`SHT_NOBITS` sections.
- **PE32+:** `b"CELLPROOF-PE64-IMG-V2\0"` + machine, entry RVA, image base, `DllCharacteristics`, `DataDirectory` entries, non-exec check on `.cprf`/`.cprfv2`, and all non-`.cprf`/`.cprfv2` sections (OOB sections rejected).
- **Thin Mach-O 64:** `b"CELLPROOF-MACHO64-IMG-V2\0"` + `cputype`, `cpusubtype`, `filetype`, `flags`, `LC_MAIN`/`LC_LOAD_DYLIB*`, segment metadata, non-exec check on `__cellproof*`, and all `LC_SEGMENT_64` sections excluding `__cellproof`/`__cellproof_v2`.
- **Fat/Universal Mach-O (`0xCAFEBABE`, `v0.13.0`):** `b"CELLPROOF-FATMACHO64-IMG-V2\0"` + `nfat_u32_le` + **EVERY** slice in header order (`b"FATSLICE"` + `cputype` + `cpusubtype` + `size` + thin slice digest). Non-Mach-O64, out-of-bounds, or overlapping slices fail closed (`MalformedMachO`).

---

## 4. `spec.lock` v1, `M-of-N` Quorum Co-Signing & Key Revocation (`cellproof_core::spec_guard`)

Canonical signing payload:
```text
cellproof-spec-lock-v1\n
<sha256_hex_lowercase>  <normalized_spec_path>\n
... (sorted lexicographically by normalized_spec_path)
```

Header lines (optional metadata before body lines):
- `# cellproof-spec-lock-v1`
- `# pubkey_ed25519: <64-hex>`
- `# sig_ed25519: <128-hex>`
- `# cosig_ed25519: <64-hex-pubkey>:<128-hex-sig>` (zero or more co-signers for `M-of-N` quorum)
- `# hmac_sha256: <64-hex>`

**Key Lists & Revocation Policy (`.cellproof/maintainer.pub`, `.cellproof/revoked.pub`):**
- One 64-hex-char Ed25519 public key per non-empty line; `#` comments and inline `# label` suffixes are ignored; duplicate keys are deduplicated.
- **Revocation Precedence:** Any key present in `revoked.pub` is **never** counted toward a quorum and is **always** rejected (`RevokedSigner` / `RevokedPceSigner`), even if still listed in `maintainer.pub`.
- **Quorum Rule:** A `spec.lock` is valid iff at least `threshold` (`M >= 1`) **distinct**, trusted, non-revoked public keys hold valid Ed25519 signatures over the canonical signing payload.

---

## 5. Spec Language v2.1 & Dynamic Arbitrary-Width Signed Contract Semantics (`v0.15.0`–`v0.20.0`)

Across **every** contract evaluator (`vacuity_ast::eval_expr`, `qfbv_solver::lower_contract_expr_dyn`,
`source_qfbv`, `binary_verify` Layer B2 both Z3 SMT-LIB2 and built-in `BvSolver`, and Lean `V4`
`auto_driver`):

- Contract variables of fixed integer types are widened into exact non-overflowing signed
  two's-complement mathematical integers (`lower_contract_expr_dyn` dynamically widens intermediate
  products and sums up to **256 bits**; `source_qfbv` uses **132-bit** `MATH_WIDTH`; Z3 `B2` uses
  **136-bit** signed bitvectors; Lean `V4` uses `BitVec 132`).
- Standard contract arithmetic (`+`, `-`, `*`, `<`, `<=`, `>`, `>=`) evaluates without 64-bit
  wraparound distortion, so unguarded machine-level 64-bit overflows (e.g., `u64::MAX + 1`
  wrapping to `0` under `result == a + b`) are **soundly refuted** with concrete counterexamples.
- Division and remainder semantics are explicit and consistent across every backend:
  - `/` and `%` — **truncated toward zero** (matching Rust, C, C++, Zig, TypeScript, and `BvSolver`).
  - `floor_div(a, b)` and `floor_mod(a, b)` — **floored toward `-∞`** (matching Python `//` and `%`).
- Specifications that intentionally describe 64-bit modular hardware arithmetic MUST opt in
  explicitly using built-ins:
  - `wrap64(x)` — unsigned 64-bit modular reduction `x mod 2^64`.
  - `wrapping_add(a, b)` — `(a + b) mod 2^64`.
  - `wrapping_sub(a, b)` — `(a - b) mod 2^64`.
  - `wrapping_mul(a, b)` — `(a * b) mod 2^64`.
- **Symbolic Bounded Slices (`Spec Language v2.1`, `v0.19.0`):**
  - Parameter types accept Rust `&[T]`/`&mut [T]`/`[T; <= N]`, Zig `[]const T`/`[]T`, Python
    `list[T]`, and TypeScript `T[]`/`readonly T[]` (`DEFAULT_SPEC_SLICE_MAX_LEN = 8`, explicit cap
    `<= N` supported).
  - Expands into symbolic `<param>.len` (`0 <= len(param) <= max_len`) plus element slots
    `<param>[0..max_len]`. Contracts reference `len(s)` and `s[i]` directly; slice indexing,
    subslicing (`s[a..b]`), and `.first()`/`.last()`/`.get(i)` enforce exact bounds against
    symbolic `s.len`.
  - Binary layers (`B2`, `--v4-auto`) fail closed on `CompositeType::BoundedSlice` unless lowered
    to explicit pointer + length ABI arguments.
- **Dynamic Fuzzing Boundary (`v0.20.0`):** `cellproof fuzz` is probabilistic dynamic execution
  (with `ASAN`/`UBSAN`, Rust `overflow-checks=on`, Zig `-OReleaseSafe`, or Python runtime) and is
  strictly capped at `V1` (`DynamicPassed`) or `V0` (`Counterexample`). It MUST NEVER emit `V2`,
  `V3`, or `V4`.

---

## 6. RUP UNSAT Proof Certificates & External DRAT Export (`cellproof_core::rup`, `v0.13.0`–`v0.17.0`)

Every `SatOutcome::Unsat` produced by the built-in CDCL SAT solver (`cellproof-qfbv-cdcl`) emits
a `RupCertificate { num_vars, original_clauses, derived_clauses }` where:
- Pre-allocation resource ceilings are enforced (`MAX_RUP_VARS = 2_000_000`, `MAX_RUP_CLAUSES = 8_000_000`).
- Literals use DIMACS 1-based signed integers (`±v`, `1 <= v <= num_vars`, `0` forbidden).
- `original_clauses` contains every deduplicated non-tautology input clause plus any unit
  assumptions `[a_i]`.
- `derived_clauses` contains every 1-UIP learnt clause in derivation order and MUST terminate with
  the empty clause `[]`.
- `verify_rup_unsat` independently checks every derived clause via pure 2-watched-literal BCP
  in `#![no_std]` (`0` external deps). If any step fails RUP (`InvalidRupStep`) or the certificate
  omits `[]` (`IncompleteRupProof`), verification fails closed and NEVER grants `V2` or `V3`.
- **Canonical External Audit Export (`v0.17.0`):** `RupCertificate::to_dimacs_cnf()`,
  `RupCertificate::to_drat_text()`, and `#![no_std]` `RupCertificate::from_dimacs_and_drat(cnf, drat)`
  enable round-trip export and third-party verification via `drat-trim` / `cake_lpr`.
- Canonical certificate digest domain: `b"CELLPROOF-RUP-CERT-V1\0"` (`rup_certificate_sha256_hex`).

---

## 7. Golden Compatibility Test Vectors

Verified continuously by `cellproof_core::receipt::tests::spec_v1_golden_compatibility_vectors`:
1. `CPRF` v1 (`V3`, `anticheat=true`, `vacuity=true`, `residuals=false`, `proved=2`, `total=2`, `receipt_sha256=[0x11;32]`, `spec_prefix=[0x22;16]`):
   - Exact header bytes `[0..16]`: `43 50 52 46 01 04 03 00 02 00 02 00 00 00 00 00`.
2. `RupCertificate` canonical 2-variable UNSAT (`original=[[1,2],[1,-2],[-1,2],[-1,-2]]`, `derived=[[1],[]]`):
   - Verified by `verify_rup_unsat` with deterministic `rup_certificate_sha256_hex`.
3. `SignedSpecLock` canonical signing bytes for `.agents/specs/a.spec.toml` pinned to `[0xaa; 32]`:
   - Exact UTF-8 bytes: `"cellproof-spec-lock-v1\naaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa  .agents/specs/a.spec.toml\n"`.

---

## 8. Shared Proof Cache & Inductive Loop Total-Correctness Rules (`v0.17.0`)

### 8.1 Content-Addressed Proof Cache (`--cache-dir` / `CELLPROOF_CACHE_DIR`)
- Domain separator: `b"CELLPROOF-PROOF-CACHE-V1\0"` hashed with SHA-256 over length-prefixed
  `CARGO_PKG_VERSION`, target name, language, function filter, required assurance level,
  `strict_spec`, `allow_partial`, `v4_auto`, normalized relative spec path + SHA-256, and sorted
  `(rel_path, sha256)` entries of the transitive `discover_source_closure`.
- Cache file layout: `<cache_dir>/v1/<hex_digest>.proof.json`.
- **Fail-Closed Validation:** Before any cached receipt is accepted, CellProof re-runs full
  `ProofReceipt::validate_invariants` and `verify_receipt_freshness` against the live workspace
  files (after `spec.lock` signature and pin validation).

### 8.2 Inductive Loop Invariants (`source_qfbv`, `V2`)
- Leading `loop_invariant(<pred>)` / `loop_invariant!(<pred>)` / `invariant!(<pred>)` annotations
  inside `while` loops trigger unbounded Hoare-logic inductive verification with mandatory
  total-correctness termination checks (`loop_decreases(<expr>)` / `decreases!(<expr>)`, or a
  verified signed 134-bit auto-variant for `<`/`<=`/`>`/`>=` conditions).
- Loops containing early `return` / `?` inside an inductive body fail closed.
- Non-terminating loops fail `rank_after < rank_before` and are refuted with a counterexample;
  independent `step_havoc_env` and `!safety_fail`-guarded `exit_havoc_env` variables prevent
  unsatisfiable exit conditions from masking inductive or termination failures.
