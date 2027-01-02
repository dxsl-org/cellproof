# Changelog

All notable changes to **CellProof** (`cellproof-core`, `cellproof-engine`, `cellproof`) are
documented in this file.

## [0.25.0] — Real-Compiler Binary Verification Upgrade & Zero-Spec Machine-Code Bug Hunter

### Tier-1 `#![no_std]` Binary Parsers, Rust v0 Demangler & GOT/IAT Resolution (`cellproof-core::binary`)
- **Pure `#![no_std]` RFC 2603 Rust v0 Symbol Demangler (`demangle_rust_v0`):** Panic-free, checked-arithmetic, recursion-bounded (`MAX_V0_DEPTH = 32`) decoder for `_R...`/`__R...` symbols (including base-62 back-references `B<base62>` and `<type>`/`<const>`/`<generic-arg>` skippers), wired directly into `normalize_symbol_name` and multi-segment `Type::method` `symbol_matches`.
- **ELF64 `.rela.dyn`/`.rela.plt` GOT & PE32+ `IMAGE_IMPORT_DESCRIPTOR` IAT Auditing:**
  - Added `parse_pe64` `DataDirectory[1]` import-table parsing so stripped Windows `.exe`/`.dll` binaries with zero COFF symbols are still audited for `BANNED_UNSAFE_IMPORTS`.
  - Added `resolve_binary_got_target` (`resolve_elf64_got_target` + `resolve_pe64_iat_target`) and `classify_panic_or_trap_symbol` (`core::panicking::*`, `unwrap_failed`, `__stack_chk_fail`, `abort`, `__assert_fail`, `__ubsan_handle_*`).

### Tier-2 Real-Compiler Decoders, PIC Jump Tables, `Win64` Shadow Space & Per-Site Trap Attribution (`cellproof-engine::binary_verify`)
- **Expanded `x86_64`, `aarch64`, and `riscv64` Machine-Code Decoders (`decoders.rs`):**
  - `x86_64`: `0x66` 16-bit prefix (`movw`/`movzw`/`cwde`/`cbw`), `cdqe`/`cltq`, `ud2` (`MicroOp::Trap`, continuing decode past trap stubs), `0xff` (`INC`/`DEC`, `ff 15` `CallIndirectGot`, `ff 25` `TailCallIndirectGot`, `ff e0..e7` `JmpReg`), `0x84`/`0x38`/`0x3a`/`0xf6`, memory + RIP-relative `test`/`cmp`/`alu` (`0xf7 /0`, `0x80`/`0x81`/`0x83`, `0x01..0x85`), `CMOVcc` (`0x0f 0x40..0x4f`), `IMUL` (`0x0f 0xaf`/`0x69`/`0x6b`), `SETcc m8`, `BT` (`0x0f 0xa3`/`0x0f 0xba /4`), and `BSWAP` (`0x0f 0xc8..0xcf`).
  - `aarch64`: general `UBFM`/`SBFM` bitfield extract (`UXTB`/`UXTH`/`SXTB`/`SXTH`/`SXTW`/`UBFX`/`SBFX`), general `MADD`/`MSUB` (`ra != 31`, unlocking ARM64 integer remainder `%`), `TBZ`/`TBNZ`, `BR Xn` (`JmpReg`), and `BRK`/`UDF` (`Trap`).
  - `riscv64`: `MULH`/`MULHSU`/`MULHU` (plus `BvNode::MulHiSu`), `JALR`/`C.JR` (`JmpReg`), and `EBREAK`/`C.EBREAK`/`UNIMP`/`C.UNIMP` (`Trap`).
- **Large-Binary `.rodata` Windowing, PIC Switch Jump Tables & `Win64` Stack ABI (`sim.rs`, `sym_dag.rs`, `smt.rs`):**
  - Always maps `.rodata` sections into `readable_ranges` and anchors local `[anchor..anchor+256]` stride-aware constant `Ite` windows inside `SymMemory::load`/`load_byte` so PIC relative switch jump tables solve in milliseconds even on 15+ MB compiled binaries.
  - Added `Win64` 32-byte home/shadow space (`[STACK_BASE + 8 .. STACK_BASE + 40]`) and ABI stack parameter slots (up to 12 scalar params across `SysVAmd64`, `Win64`, `Aapcs64`, and `Riscv64Lp64`).
  - Separated per-site `BinaryTrapSite` tracking from `unwind_fail`, intercepting direct, `.plt`, and GOT/IAT calls to panic/UBSAN/assert/abort symbols as noreturn traps with exact DWARF `.debug_line` counterexample PC resolution.

### Zero-Spec Machine-Code Binary Bug Hunter (`cellproof hunt <binary>`, `inspect-bin --hunt`, MCP)
- Created `crates/cellproof-engine/src/binary_verify/hunt.rs` (`BinaryHuntOptions`, `hunt_binary_bytes`, `hunt_binary_file`) with 2-stage incremental `QF_BV` + `#![no_std]` RUP verification, DWARF `.debug_line` attribution, hybrid fail-closed handling for unanchored caller pointers and Rust closed-enum jump tables, and unified `HuntSuiteReport` + SARIF 2.1.0 output.
- Auto-detected ELF64 / PE32+ / Mach-O 64 binaries in `cellproof hunt <binary>` (or `--lang binary`), added `cellproof inspect-bin <binary> --hunt [--unwind N]`, and exposed optional `hunt`/`unwind` parameters on MCP `proof_inspect_bin` (preserving all 9 pinned tool names).
- **Live Self-Dogfood Verification:**
  - Source 3-crate dogfood: **`126 VerifiedSafe`**, **`0` `bugs_found`** across 84 files / 963 functions.
  - Real 15+ MB `./target/debug/cellproof` ELF64 binary dogfood: proved **`9` real compiled x86_64 functions `VerifiedSafe` (`rup_checked=true`)** directly from machine code with **`0` false positives**, plus end-to-end `rustc -g` binary hunt proving safe functions and catching real `ArithmeticOverflow` & `DivisionByZero` bugs with exact DWARF `.rs` line numbers.

## [0.24.0] — Tuple Structs, Tagged Payload Enums, Structural Equality, Match Guards & Pure `&str` Processing (`124 VerifiedSafe`)

### Deeper Real-World Rust Idiom Coverage (`source_qfbv`, `bug_hunt`)
- **Tuple Structs, Structural `==`/`!=`, & Canonical Tagged Single-Payload Algebraic `enum`s:**
  - Extended `collect_module_structs` to support Rust tuple structs (`struct Lit(u32);`, `struct SplitMix64(u64);`), tuple-struct construction `Self(v)` / `Name(v)`, and numeric field assignment (`self.0 = ...;`, `self.0 += ...;`).
  - Added recursive structural equality `eval_symval_eq` for `Option == Option`, `Result == Result`, tuples, local structs, and tagged enums (unlocking `CancelVerifyJob::decode` and `Option<T> == Some(...)` comparisons).
  - Added canonical tagged single-scalar-payload `enum` modeling (`collect_tagged_enums`, e.g., `BinaryArch { X86_64, Aarch64, Riscv64, Unknown(u32) }`, `TriOp`), recursive slice/array/struct enum-field domain constraints (`apply_domain_at_segments` for `&[TriOp]` and `TargetTriple`), and fixed `SExpr::Cast` not to leak target type hints into operand evaluation (`(self.var() + 1) as i32`).
- **Control Flow, `cfg!`, Match Guards, Statement-Valued Match Arms & Multi-Variable Pattern Binding:**
  - Modeled Rust `cfg!(...)` as a symbolic unconstrained boolean (simultaneously proving all target OS/arch branches such as `TargetTriple::host_default`), `if let` in expression position, `match` arm guards (`pat if cond => ...`), statement-valued `match` arms (`=> x += 1,`, `=> debug_line = Some(...),`), `debug_assert!` / `assert_eq!` / `debug_assert_eq!`, and multi-variable bindings in `Some((a, b))` across `Match`, `IfLet`, and `LetElse`.
- **Pure `&str` / UTF-8 `.chars()` Methods & Demand-Driven UTF-8 Precondition:**
  - Added `.trim_start_matches()`, `.trim_end_matches()`, `.trim_matches()`, `.find()`, `.rfind()` (with constant-needle fast path), `.split_once()`, `.rsplit_once()`, linear O(`cap + 1`) `.split(delim).any()`/`.all()`, stateful UTF-8 `Chars<'a>` (`.chars().next()` with O(1) 3-mux shift, `.chars().any()`, `.chars().all()`), and `char::len_utf8()`, applying the RFC-3629 UTF-8 `&str` precondition strictly on demand when `.chars()` is invoked.
- **Self-Dogfooding Bug Fixes Caught in Core SAT Solver & Differential Fuzzer (`124 VerifiedSafe`, `0` Bugs, `0` False Positives):**
  - Expanding dogfood coverage jumped unique `VerifiedSafe` functions across all 83 production files from `107` -> **`124`** (**`69 / 256`** in `cellproof-core`, **`51`** in `cellproof-engine`, `4` in `cellproof-cli`), with `0` `bugs_found` and `0` false positives.
  - Caught & fixed 5 real latent bugs in CellProof's own SAT solver & differential fuzzer:
    1. `crates/cellproof-engine/src/diff_fuzz.rs` (`SplitMix64::next_usize`): guarded `bound == 0` div-by-zero panic.
    2. `crates/cellproof-engine/src/diff_fuzz.rs` (`SplitMix64::next_edge_or_rand` & `sign_extend_to_i128`): guarded `width == 0` underflow and `width > 64` shift-overflow panics.
    3. `crates/cellproof-engine/src/qfbv_solver.rs` (`Lit::from_signed` & `Lit::to_signed`): eliminated `s == 0` panic/underflow and `-i32::MIN` negation overflow on `self.0 >= 0xFFFF_FFFE`.
  - Raised continuous CI self-dogfood gate in `hunt_self_dogfoods_cellproof_core_with_zero_false_positives` from `>= 60` to **`>= 68`** unique `VerifiedSafe` functions in `cellproof-core`.

## [0.23.0] — Deep Rust Idiom Coverage (107 `VerifiedSafe` Self-Dogfood, 19 Binary/PCE/DWARF/ELF Overflow Fixes)

### Production Source-Layer TCB Expansion (`source_qfbv`, `bug_hunt`)
- **Rust Unary `!` Bitwise Complement & Expanded Module `const` / Array Repeat Folding:**
  - Fixed Rust unary `!` on integer operands to implement `core::ops::Not` bitwise complement (while preserving C/C++/TS logical `!int -> int == 0`), unlocking signed LEB128 (`!0i64 << shift`) and bitmask checks (`flags & !0x000f`).
  - Extended `collect_module_consts` to fold chained binary integer operators (`+`, `-`, `*`, `<<`, `>>`, `|`, `&`, `^`), resolve earlier `const` references, collect byte-string/string/alias constants (`const MAGIC: [u8; 4] = *b"CPRF";`, tracking bracket depth inside `[u8; 4]`), and allow constant identifiers in `[init; CONST_LEN]` array repeats.
- **Checked `.try_into()`, `.copy_from_slice()`, `.as_str()`/`.as_slice()`, `.contains()`, Range `.contains()`, & Exact RFC-3629 `core::str::from_utf8`:**
  - Propagated fixed-array target lengths into slice `.try_into()` calls (`u16/u32/u64/i16/i32/i64::{from_le_bytes, from_be_bytes}` and `let a: [T; N] = ...`) with a fail-closed soundness guard refusing `K > slice_cap` so oversized packet decoders are never vacuously proved.
  - Modeled mutable `dst.copy_from_slice(&src)` / `dst[a..b].copy_from_slice(&src)` checking both slice bounds (`IndexOutOfBounds`) and exact length equality (`ExplicitPanicOrAssert`).
  - Modeled parenthesized Rust ranges `(a..=b).contains(&x)`, slice/substring `.contains(...)`, `.as_str()`/`.as_slice()`, and an exact 8-state RFC-3629 symbolic UTF-8 DFA for `core::str::from_utf8` / `std::str::from_utf8` returning `Result<&str, u8>`.
- **`let-else`, Catch-All Match Bindings, Enumerated Loops, & Inline Combinator Closures:**
  - Added Rust `let Some(v) / Ok(v) / Err(e) / None = expr else { ... };`, bare wildcard match bindings (`other => ...`), `for &b` / `for (i, &b) in slice.iter().enumerate()[.skip(n)]`, inline combinator closures (`|| ...`, `|x| ...`, `u8::is_ascii_*` fn refs) across `bool`/`Option`/`Result`/bounded slices (`.then`, `.then_some`, `.unwrap_or_else`, `.or_else`, `.ok_or`, `.ok_or_else`, `.map`, `.map_or`, `.and_then`, `.is_some_and`, `.is_ok_and`, `.any`, `.all`, `.position`, `.rposition`, O(`cap`) `.filter().count()`).
  - Aligned `hunt_function_safety_qfbv` loop unwind floor with bounded slice parameter capacity (`max_slice_cap + 1`) and increased parallel hunt worker stack size (`16 MB`, plus `#[inline(never)]` cold evaluators) to eliminate spurious `UnwindInconclusive` and debug-build stack overflows.
- **Self-Dogfooding Bug Fixes Caught Across Binary/PCE/DWARF/ELF/Lifter Parsers:**
  - Expanding dogfood coverage jumped unique `VerifiedSafe` functions across all 83 production files from `66` -> **`107`** (**`65 / 256`** in `cellproof-core` alone, `38` in `cellproof-engine`, `4` in `cellproof-cli`), with **`0` `bugs_found`** and **`0` `unwind_inconclusive`**.
  - `cellproof hunt` directly uncovered **17 real latent `usize` arithmetic overflow bugs** (`off + 2/4/8` before `.get(...)`) across `crates/cellproof-core/src/binary/mod.rs`, `crates/cellproof-core/src/binary/dwarf.rs`, `crates/cellproof-core/src/pce.rs`, `crates/cellproof-engine/src/binary_verify/mod.rs`, and `crates/cellproof-engine/src/adapters/lean_v4/lifters.rs` (plus **2 ELF64 header `hdr + 64` overflows** in `crates/cellproof-core/src/receipt.rs`). Fixed all 19 sites with `checked_add(...)` and re-proved all 17 reader functions `VerifiedSafe` (`rup_checked=true`).
  - Raised continuous CI self-dogfood gate in `hunt_self_dogfoods_cellproof_core_with_zero_false_positives` from `>= 40` to **`>= 60`** unique `VerifiedSafe` functions in `cellproof-core`.
- **Rust Dynamic Fuzzing Upgrades (`source_fuzz.rs`, Strictly `V1`):**
  - Added lifetime-parameter stripping (`fn foo<'a>(s: &'a str)`), local closed C-like `enum` auto-discovery, `Option<T>` synthesis, and rich ASCII/punctuation/multibyte-UTF-8 string generation while keeping `assurance_level` strictly capped at `V1`.

## [0.22.0] — Expanded Real-World TCB Dogfood Coverage (DWARF, Wire, Enums, `&mut self`, `&str` & Struct Fuzzing)

### Binary/Wire/DWARF Parser Coverage & Soundness (`source_qfbv`, `bug_hunt`)
- **Checked Range `.get(a..b)`, Bit-Level Endian Byte Ops & `T::try_from`:**
  - Modeled Rust checked range subslicing (`slice.get(a..b)`, `.get(a..=b)`, `.get(a..)`, `.get(..b)`, `.get(..)` returning `Option<&[T]>` with zero false OOB traps), zero-gate bit-level `u16`/`u32`/`u64`/`i16`/`i32`/`i64` `from_le_bytes`/`from_be_bytes`/`to_le_bytes`/`to_be_bytes`, lossless/checked `u8..isize::try_from(x)` returning `Result`, and constant-length array types `[T; CONST_NAME]`.
- **Closed C-Like Enums, Rich Local Structs (`Cursor<'a>`, `TargetTriple`), `&mut self` Propagation & Qualified Method Deduplication:**
  - `collect_closed_enums` soundly distinguishes pure unit-variant enums (constraining parameters/`self` to exact legal discriminants and resolving `Self::Variant`) while excluding payload enums (such as `BinaryArch::Unknown(u32)`).
  - Upgraded `collect_module_structs` for lifetime-parameterized structs (`struct Cursor<'a>`) with slice/array/enum/nested-struct fields, `Self { ... }` shorthand struct literals, and `&mut self` receiver write-back across helper method calls.
  - Deduplicated qualified method names (`Type::method`) in `inspect_source_functions` so `cellproof hunt` analyzes each method once with clean qualified names.
- **Control Flow & Pure `&str`/`&[u8]` Methods:**
  - Added Rust `while let Some(v) = expr { ... }` / `Ok(v)` / `Err(e)` desugaring, tuple pattern matching `match (a, b) { (p1, _) => ... }`, and `.starts_with()`, `.ends_with()`, `.strip_prefix()`, `.strip_suffix()`, `.trim()`/`.trim_start()`/`.trim_end()`, `.to_ascii_lowercase()`/`.to_ascii_uppercase()`, and `.eq_ignore_ascii_case()`.
- **Self-Dogfooding Bug Fixes Caught in `#![no_std]` DWARF Parser (`crates/cellproof-core/src/binary/dwarf.rs`):**
  - Expanding dogfood coverage jumped unique `VerifiedSafe` functions from `34` -> **`66`** across all 83 production files (`17` -> **`44`** in `cellproof-core` alone, including `Cursor::read_uleb128` at 61,012 clauses + 168 RUP steps, `wire.rs` `from_wire`/`as_str`, `spec_guard`, `vacuity_ast`, `bundle_guard`), and caught 3 real latent `usize` addition overflows in `Cursor::read_u16` (line 41), `Cursor::read_u32` (line 47), and `Cursor::read_u64` (line 53). Fixed all 3 with `self.pos.checked_add(...)` and re-proved all 3 `VerifiedSafe` (`rup_checked=true`).
  - Raised continuous CI self-dogfood gate in `hunt_self_dogfoods_cellproof_core_with_zero_false_positives` to `>= 40` unique `VerifiedSafe` functions in `cellproof-core`.
- **Rust Local Struct & Fixed-Array Dynamic Fuzzing (`source_fuzz.rs`):**
  - Upgraded `run_rust_fuzz` to auto-discover local `struct` definitions (`CapRights` in `cspace.rs`) and fixed arrays `[T; N]` / `&[T; N]` via `core::array::from_fn`, keeping `assurance_level` strictly capped at `V1`.

## [0.21.0] — Real-World Self-Dogfooding & Production Source-Layer Hardening

### Production Parser, Lexer & Soundness Upgrades (`source_qfbv`, `bug_hunt`)
- **Literal-Preserving, Per-Token Non-Aborting Lexer (`lex_source_code`):**
  - Replaced anti-cheat `strip_comments_and_strings` pre-stripping in `source_qfbv` with a dedicated line-preserving lexer that natively tokenizes byte/char literals (`b'_'`, `'A'`, `'\n'`, `'\xHH'`, `'\u{...}'`), raw/byte/UTF-8 string literals (`"..."`, `b"..."`, `r#"..."#`), Rust lifetimes (`'a`, `'static`, `'_`), and emits per-token `Tok::Unsupported` markers instead of aborting entire files on a single float or exotic macro token (eliminating 43/83 file-level lexer aborts during self-dogfooding).
- **Brace-Synchronized Function Recovery & Sound Typed-Parameter Refusal:**
  - `parse_module_functions` now synchronizes cleanly to each function's closing `}` on body parse errors, skips `macro_rules!`, handles `impl<'a> Type<'a>` + `Self`, and records `unmodeled_reason` whenever a statically typed parameter or `&self` receiver is unmodeled — ensuring `cellproof hunt` NEVER silently substitutes `u64` for an unmodeled struct/trait parameter.
- **High-Frequency Production Idioms (`parser.rs`, `exec.rs`):**
  - Added top-level module `const` folding (`collect_module_consts`), Rust `matches!(scrutinee, pat1 | pat2 | a..=b)`, `&expr` borrow expressions, `&str` as `[u8; <= 16]` with fail-closed slice/string length bound checking (`eval_slice_eq` + `MatchPat::Bytes`), `.as_bytes()`, `u8`/`char` ASCII methods (`.is_ascii_*`, `.to_ascii_*`), and lossless `u8`/`u16`/`u32`/`u64`/`usize`/`i16`/`i32`/`i64`/`isize` `::from(...)` conversions.
- **Self-Dogfooding Bug Fixes Caught by `cellproof hunt` Across CellProof's Own 83 Production Files:**
  - Fixed 3 genuine latent panic bugs discovered directly by running `cellproof hunt` on CellProof (`1,290` functions analyzed, `34` production functions mathematically proved `VerifiedSafe` with `#![no_std]` RUP proofs, `0` false positives):
    1. `crates/cellproof-core/src/lexer.rs` (`at_boundary`): added `i > bytes.len()` guard preventing `bytes[i - 1]` OOB panic.
    2. `crates/cellproof-engine/src/adapters/lean_v4/lifters.rs` (`rv_sext`): guarded `bits == 0` / `bits >= 64` preventing shift-overflow/underflow panic.
    3. `crates/cellproof-engine/src/binary_verify/mod.rs` (`sext_bits`): guarded `bits == 0` / `bits >= 32` preventing shift-overflow/underflow panic.
  - Added continuous self-dogfood regression test `bug_hunt::tests::hunt_self_dogfoods_cellproof_core_with_zero_false_positives`.

## [0.20.0] — Source-Layer Phase 3 (Hybrid Dynamic Spec-Guided Property Fuzzer + `ASAN`/`UBSAN`)

### Dynamic Bug Discovery Beyond the Static Subset (`source_fuzz.rs`, `cmd_fuzz.rs`)
- **Hybrid Dynamic Spec-Guided Property Fuzzer (`cellproof fuzz <entry> [--spec <spec.toml>] [--fn <name>] [--runs N] [--seed S] [--sanitizer auto|address,undefined|none] [--json]`):**
  - Covers real-world functions using heap allocation (`Vec<T>`, `String`, `malloc`/`free`), deep loops, or C/C++ raw pointers outside the static `source_qfbv` subset across **C**, **C++**, **Rust**, **Zig**, and **Python**.
  - Extracts boundary witnesses from `.spec.toml` via `explain_spec_witnesses_qfbv` to seed edge-case inputs alongside deterministic SplitMix64 fuzzing, checks `requires`/`ensures` dynamically, and runs C/C++ drivers under live `-fsanitize=address,undefined -fno-sanitize-recover=all -fno-inline` (volatile return sinks prevent DCE from masking pure-function bugs), Rust under `rustc -C overflow-checks=on` + `catch_unwind`, Zig under `zig run -OReleaseSafe`, and Python under `python3`.
  - **Fail-Closed TCB Boundary:** Dynamic fuzzing is probabilistic and **NEVER** grants `V2`, `V3`, or `V4` — clean runs emit strictly `V1` (`DynamicPassed`); any crash, panic, AddressSanitizer/UBSan violation, or postcondition failure emits `V0` (`Counterexample`) with reproducing inputs and captured sanitizer diagnostics.

## [0.19.0] — Source-Layer Phase 2 (Bounded Slices, Control-Flow, Local Structs/`impl`, Tuples & Std Intrinsics)

### Application-Level Language Coverage (`vacuity_ast.rs`, `qfbv_solver.rs`, `source_qfbv`)
- **Symbolic Bounded Slices (`Spec Language v2.1`):**
  - Added `CompositeType::BoundedSlice { elem, max_len, mutable }` (`DEFAULT_SPEC_SLICE_MAX_LEN = 8`) parsing Rust `&[T]`/`&mut [T]`/`[T; <= N]`, Zig `[]const T`/`[]T`, Python `list[T]`, and TypeScript `T[]`/`readonly T[]`, with symbolic `len(s)` (`0 <= s.len <= max_len`), subslicing (`s[a..b]`/`s[a:b]` with bounds & ordering traps), `.is_empty()`, `.first()`, `.last()`, and `.get(i)`.
- **Expanded Control Flow & Local Types (`source_qfbv`):**
  - Added loop `break`, `continue`, `loop { ... }`, `for x in slice` iteration, automatic module-local `struct` discovery + Rust `impl StructName { ... }` method dispatch (`&self`/`&mut self`), and tuple destructuring (`let (a, b) = ...`, Python tuple unpacking).
- **Standard Arithmetic, Bitwise & `Option`/`Result` Intrinsics:**
  - Modeled Rust `.checked_*`, `.overflowing_*`, `.saturating_mul`, `.clamp`, `.count_ones`, `.leading_zeros`, `.trailing_zeros`, `.is_power_of_two`, `.swap_bytes`, `.rotate_left`/`.rotate_right`, `.expect`, `.unwrap_or_default`, `.ok`, Zig `@addWithOverflow`/`@subWithOverflow`/`@mulWithOverflow`/`@clz`/`@ctz`/`@popCount`/`@min`/`@max`, and C `__builtin_clz*`/`__builtin_ctz*`/`__builtin_popcount*`.

## [0.18.0] — Source-Layer Phase 1 (Zero-Spec Symbolic Bug Hunter `cellproof hunt`, Exact Line Attribution & Explicit Panics)

### Zero-Spec Bug Detection & Exact Source Attribution (`bug_hunt.rs`, `cmd_hunt.rs`, `source_qfbv`, `mcp.rs`)
- **Zero-Spec Symbolic Bug Hunter (`cellproof hunt [paths...] [--lang] [--fn] [--unwind] [-j] [--format text|json|sarif]`):**
  - Recursively scans Rust, Zig, C, C++, Python, and TypeScript sources **without requiring any `.spec.toml`** and classifies each function via 2-stage incremental `solve_with_assumptions` + `#![no_std]` RUP UNSAT proof checking into `VerifiedSafe`, `BugFound` (concrete crashing inputs, 0% false positives), `UnwindInconclusive`, or `SkippedUnsupported`, with native SARIF 2.1.0 output for GitHub Code Scanning.
- **Exact Source-Line Counterexample Attribution & Explicit Panic Modeling:**
  - Added parallel line tracking (`lex_code` -> `Stmt::Line(u32)`) and per-site `SafetySite` classification (`DivisionByZero`, `ArithmeticOverflow`, `IndexOutOfBounds`, `ShiftOverflow`, `UnwrapOnNoneOrErr`, `ExplicitPanicOrAssert`, `SliceBoundsError`) pinning every counterexample to the exact failing source line.
  - Modeled explicit panics/traps (`panic!`, `unreachable!`, `todo!`, `.expect(...)`, Zig `@panic`/`unreachable`, C `abort()`, Python `raise`, TypeScript `throw`).
- **Read-Only MCP Tool `proof_hunt` (`mcp.rs`):**
  - Added host-pinned, path-confined (`resolve_confined_path`, `MAX_MCP_SCAN_FILES`) read-only `proof_hunt` tool (9 pinned MCP tools total).

## [0.17.0] — Phase 15 (Pre-1.0 LTS Readiness: Zero-Dep LSP, Git-Diff `--changed` + Shared Proof Cache, Inductive Loop Invariants, DRAT Export & Supply-Chain Attestation)

### Developer Experience & Incremental Scale
- **Zero-Dependency Pure Safe-Rust Language Server (`cellproof lsp`, `cmd_lsp.rs`):**
  - Added LSP 3.17 stdio server (`Content-Length` framed with strict 8 MiB payload ceilings, 0 new dependencies) supporting `initialize`, `didOpen`/`didChange`/`didSave`/`didClose`, `hover`, `shutdown`, and `exit`.
  - Emits `< 1 ms` live `textDocument/publishDiagnostics` for source files (Anti-Cheat Layer-1 + Verifiable Subset findings) and `.spec.toml` files (TOML/predicate syntax, vacuity, `WeakSpec`, and `spec.lock` drift) plus Markdown contract/receipt `hover` cards.
- **Git-Diff Incremental `check --changed [--base <rev>]` & Content-Addressed Proof Cache (`--cache-dir` / `CELLPROOF_CACHE_DIR`):**
  - `--changed` (and optional `--base <rev>`, rejecting flag-injection refs starting with `-`) filters workspace targets via transitive `discover_source_closure` + spec intersections with global trust-root invalidation (`cellproof.toml`, `spec.lock`, `.cellproof/*`), failing closed if an unaffected target lacks a fresh receipt.
  - Shared CAS proof cache (`CELLPROOF-PROOF-CACHE-V1\0`) restores validated `ProofReceipt`s across monorepo/CI checkouts in `< 1 ms` after re-checking `verify_receipt_freshness` against live workspace files.

### Soundness, Proof Portability & Supply-Chain Hardening
- **Total-Correctness Inductive Loop Invariants (`source_qfbv`):**
  - Added `loop_invariant(...)` / `loop_invariant!(...)` / `invariant!(...)` and `loop_decreases(...)` / `decreases!(...)` across Rust, Zig, C, C++, Python, and TypeScript for unbounded `while` loop verification at `V2`.
  - Uses independent `step_havoc_env` and `!safety_fail`-guarded `exit_havoc_env` states with mandatory verified 134-bit decreasing measures so non-terminating loops cannot mask failures or restrict input parameters.
- **Canonical DIMACS CNF / DRAT Export & `#![no_std]` Importer (`cellproof_core::rup`):**
  - Added `RupCertificate::to_dimacs_cnf`, `to_drat_text`, and `from_dimacs_and_drat` (skipping `d ... 0` deletion hints and enforcing pre-allocation ceilings) so every `cellproof-qfbv-cdcl+rup` UNSAT proof can be audited by external checkers (`drat-trim`, `cake_lpr`).
- **Expanded 4th Differential Fuzzing Harness (`diff_fuzz.rs`):**
  - Added `run_contract_and_isa_flags_differential_fuzz` cross-checking dynamic-width contract lowering vs `vacuity_ast::eval_expr` + DIMACS/DRAT RUP round-trips, `x86_64`/`aarch64` carry & signed-overflow flags + `MulWide` against 128-bit reference arithmetic and universal `B2` (`V3` + RUP), and inductive loop soundness/refutation.
- **Container Scratch Fix, Supply-Chain CI, Static Musl Releases & Canonical Architecture Docs:**
  - Moved `compile_single_target` scratch/Cargo `--target-dir` into `out_dir` (auto-cleaned) and mapped `extra_env` paths in `ContainerRunner::run` into `/work`.
  - Added `cargo-deny` `supply-chain` job to `.github/workflows/ci.yml`, static `x86_64`/`aarch64` Linux musl targets + `actions/attest-build-provenance@v2` SLSA attestation to `.github/workflows/release.yml`, and published canonical [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) alongside updated [docs/SPECIFICATION_V1.md](docs/SPECIFICATION_V1.md) and [docs/THREAT_MODEL.md](docs/THREAT_MODEL.md).

## [0.16.0] — Phase 14 (Modular Summaries, OS Spec-Guard Sandbox, `#![no_std]` DWARF & Tri-Arch Lean V4 Parity)

### Modular Inter-Procedural Verification & Diagnostics
- **Modular Call Summaries (`source_qfbv`, `binary_verify`, `adapters`):**
  - Added `CalleeContractSummary` and `VerifyRequestContext::callee_contracts`, automatically populated from sibling `[[functions]]` across `verify`, `build`, `check`, `cegis`, and `daemon`.
  - Both `source_qfbv` (`V2`) and `binary_verify` (`V3`, Z3 136-bit SMT-LIB2 + built-in `BvSolver`) abstract non-recursive callees in `O(1)` by asserting callee `requires` at each call site, havocking caller-saved registers, and assuming `path ==> callee.ensures` (preventing unsound self/cyclic summaries).
- **OS-Level Spec-Guard Sandbox (`cellproof sandbox`):**
  - Added pure Safe-Rust `cellproof sandbox [--root <dir>] [--strict] [--json] -- <cmd...>` enforcing read-only protected trust-root mounts via Linux `bwrap` or macOS `sandbox-exec`, with `--strict` fail-closed mode, temporary read-only fallback, and mandatory pre/post SHA-256 protected-path + `spec.lock` attestation (exit `2` on mutation).
- **Pure `#![no_std]` DWARF `.debug_line` Source-Line Mapper (`cellproof_core::binary::dwarf`):**
  - Implemented 0-dependency DWARF v2–v5 `.debug_line` / `__debug_line` parsing for ELF64, PE32+, and Mach-O 64 (`resolve_binary_addr_line`, `resolve_debug_line_addr`), populating exact `(file, line)` locations on `B2` binary counterexamples.
- **Tri-Arch Lean 4 `V4` Parity (`CellProofArm64`, `CellProofRiscv64`, `lifters.rs`):**
  - Extended `CellProofArm64` and `CellProofRiscv64` with `entryState`, abstract `stack`/`memBase`/`memSlice`, `fetchByte`, `pushReg`/`popReg`/`loadByteChecked`, `.ret` stack-emptiness checks, and ARM64 `addFlags`/`adds*`/`subs*`/`cmn*` decoding.
- **Multi-Function CLI, Freshness & Toolchain Hardening:**
  - `cegis diagnose`/`run` verify all `[[functions]]` entries; `explain-spec` supports `--fn` filtering and `functions[]` output; `check`/`build` extract ABI `param_order` from source.
  - `freshness.rs` resolves Rust `#[path = "..."]`/`include!`, TypeScript relative `import`/`export`, and Lean `import Mod.Sub` local dependencies.
  - `ContainerRunner` caches container `command -v` probes, maps exit `127` to `ToolUnavailable`, and passes `--user uid:gid` on Unix (0 `unsafe`).
  - Hardened `docker/Dockerfile.{zero-llvm,toolchains}` (HTTPS QBE clone, `v0.16.0`) and GitHub Actions workflows (least-privilege `permissions`, `--require-hardening` release self-audit, CI `doctor` + `sandbox` smoke checks).

## [0.15.0] — Phase 13 (Mathematical & ISA Soundness Closure)

### Solver, Language Semantics & `B2` Machine-Code Soundness
- **Dynamic Arbitrary-Width Contract Math & Exact 132-Bit `source_qfbv` (`qfbv_solver.rs`, `source_qfbv`):**
  - Fixed `shift_overflow_mask` width truncation, added `bv_const_i128`, and unified dynamic-width `lower_contract_expr_dyn` (up to 256-bit signed exact widening + RUP UNSAT verification in vacuity/weak-spec checks).
  - Raised `source_qfbv` `MATH_WIDTH` to 132 with exact widened `checked_mul` overflow tracking, C/C++ `< 32`-bit integer promotion to `i32`, and shift-count bounds safety checks (`Rust`/`Zig`/`C`/`C++`).
  - Added `floor_div` / `floor_mod` across `vacuity_ast`, `vacuity_smt`, `qfbv_solver`, `binary_verify`, and Lean `V4` `auto_driver`; fixed SMT-LIB2 `/` and `%` to truncated-toward-zero semantics.
- **`B2` Binary Verifier & `ET_REL` Hardening (`binary/elf64.rs`, `binary_verify`):**
  - Refused `ET_REL` symbols with unapplied relocations (`UnrelocatedObject`).
  - Implemented exact `FlagOp::{Sub, AddX86, AddArm64, Logic}` carry/overflow semantics, `MulWide`/`BvNode::MulHi`, `#DE` divide trap checks, non-REX high-byte refusal + `MovLow8`, `SymMemory` read/write bounds + large `.rodata` protection, top-level `Ret` stack/return-address checks, raw-pointer multi-pointer aliasing refusal, and 136-bit Z3 + dynamic `BvSolver` contract lowering.
  - Removed unsound `isa-boundary-sim` auto-`Proved` fallback and stopped `MAX(source, binary)` assurance inflation in `compiler.rs`/`cmd_verify.rs`.
- **Lean `V4` & External Adapter Fail-Closed Closure:**
  - Upgraded `auto_driver.rs` to exact `BitVec 132` contract math + sub-64 ABI input guards; Mode B and `zig_zean` refuse trivial `: True` or unbound theorems; `c_cn` keeps `.spec.toml` authoritative; `ts_pure_smt` checks exact function boundaries & `SafeInt53` return bounds; `Verus`/`Kani`/`ESBMC`/`CrossHair` fail closed if contract harness synthesis fails, and `KaniAdapter` runs full subset/vacuity/weak-spec gates.

## [0.14.0] — Phase 12 (Security & Trust-Chain Closure)

### Cryptographic, Trust-Root, MCP & Daemon Hardening
- **Tier-1 `rup.rs` & `pce.rs` Hardening:** Added pre-allocation ceilings (`MAX_RUP_VARS`, `MAX_RUP_CLAUSES`), rejected conflicting dual trailer + embedded `CPRF v2` attestations (`AmbiguousPceAttestation`), and hardened PE32+ (`DataDirectory`, non-exec `.cprf`, OOB sections) and Mach-O 64 (segment metadata, non-exec `__cellproof*`, `LC_MAIN`/`LC_LOAD_DYLIB*`) image digests.
- **Structured `bundle_guard` & Mandatory Lock Enforcement:** Replaced substring Cargo checks with structured `toml::Value` parsing, wired workspace-root discovery into `AdapterRegistry::verify` and `compiler.rs`, made `spec.lock` auto-discover `.cellproof/maintainer.pub` failing closed (`MissingPubKey`) + enforcing `UnpinnedSpec` across `verify`, `build`, `cegis`, `check`, `receipt`, and `mcp`.
- **MCP, Daemon & Gate Closure:** Pinned `threshold`/`revoked` on `McpPinnedConfig` with `ArgAction::Set` and 2 MiB stdin line bounds; fixed daemon/build path traversal, 64-bit CSPRNG `job_id`s, `--transport both` watch-dir polling, and error propagation; protected `cellproof.toml`/`.agents/hooks`/`.git/config`, symlinks, malformed PreToolUse JSON, and tracked trust-root git cleanliness in `cmd_gate`/`cmd_agent`/`cmd_doctor`.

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
