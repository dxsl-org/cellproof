---
name: cellproof
description: CLI-first formal verification, multi-format binary verification (ELF64 / PE32+ / Mach-O 64), hybrid cross-platform compiler, and universal Spec-Guard for Rust, Zig, C, C++, and Python (plus optional TypeScript).
---

# CellProof v0.25 — Universal OS & AI Coding Agent Skill

Use the single cross-platform `cellproof` binary during your implementation, zero-spec bug hunting (`hunt`), dynamic `ASAN`/`UBSAN` property fuzzing (`fuzz`, `V1` max), compilation, PCE signing, OS-level `sandbox` execution, live IDE `lsp` diagnostics, draft spec inference, parallel/incremental/cached/watch workspace `check`, `doctor` diagnostics, Zero-Manual-Proof `--v4-auto`, and multi-function Auto-CEGIS self-repair loop across Linux, macOS, Windows, and CellOS (with built-in Zero-Prover offline `V2` source verification covering bounded slices, subslices, `break`/`continue`/`loop`/`for-each`, local structs + Rust `impl` methods, tuples, std arithmetic/bitwise intrinsics, inductive `loop_invariant`/`loop_decreases` proofs, modular inter-procedural call summaries, independent `#![no_std]` RUP/DRAT UNSAT proof checking + `#![no_std]` DWARF `.debug_line` source mapping, fail-closed `spec.lock` + Key Revocation Lists + `M-of-N` quorum co-signing, and Zero-Z3 `V3` binary verification).

## Hard Rules (Non-Negotiable)
1. **Spec-Guard:** NEVER edit files under `.agents/specs/**`, `.cellproof/**`, `.git/hooks/**`, `.claude/**`, `.omy/**`, `.opencode/**`, or `.cursor/**`. Specs are authored/approved and cryptographically signed by a human via `cellproof lock-spec --sign`.
2. **Zero Cheating:** NEVER insert `sorry`, `admit`, `axiom`, `verifier::admit`, `verifier::external_body`, `kani::assume(false)`, `__ESBMC_assume(0)`, `# crosshair: off`, `@setRuntimeSafety(false)`, `@ts-ignore`, or `as any`.
3. **Language & Binary Scope:**
   - **Compiled (`rust`, `zig`, `c`, `cpp`):** Verify both source code AND compiled binaries (`B1` PE32+/ELF64/Mach-O 64 hardening + `B2` Zero-Z3 `QF_BV + CDCL` V3 across x86-64/ARM64/RISC-V 64 + `V4` Lean 4) with embedded `CPRF` v1 / Ed25519-signed `CPRF` v2 PCE attestations.
   - **Interpreted / Source-Only (`python`, optional `typescript`):** Source verification only (`V2`); never invoke binary build or `inspect-bin` on Python/TypeScript.
4. **Independent Gate:** Your work is not done until `cellproof gate stop` and `cellproof gate pre-commit` pass against the committed `.cellproof/maintainer.pub`.

## CEGIS, PCE & Cross-Build Workflow
1. **Zero-Spec Bug Hunt, Fast Preflight (`< 1 ms`), Dynamic Fuzz (`V1` max) & Parallel / Watch Suite:**
   ```bash
   cellproof hunt src/ [--format text|json|sarif]
   cellproof hunt dist/linux-x64/app [--format text|json|sarif]
   cellproof inspect-bin dist/linux-x64/app --hunt [--unwind 8] [--json]
   cellproof fuzz <entry_file> [--spec .agents/specs/<target>.spec.toml] [--fn <name>] [--runs 1000] [--sanitizer auto|address,undefined|none] [--json]
   cellproof doctor [--root .] [--json]
   cellproof scan --json <changed_files...>
   cellproof check [-j 4] [--changed] [--base HEAD] [--cache-dir ~/.cache/cellproof] [--format text|json|sarif|junit] [--sign] [--force]
   cellproof check --watch --poll-ms 500
   cellproof lsp [--root .]
   cellproof sandbox [--root .] [--strict] -- <agent_cmd...>
   ```
2. **Structured Auto-CEGIS Diagnostics & Autonomous Repair Loop:**
   ```bash
   # Emit structured JSON counterexamples & Spec-Guard repair directives
   cellproof cegis diagnose <entry_file> --spec .agents/specs/<target>.spec.toml [--binary dist/linux-x64/libtarget.so] --strict-spec --json

   # Bounded Verify -> Counterexample -> Synthesize -> Re-Verify loop with automatic rollback on failure
   cellproof cegis run <entry_file> --spec .agents/specs/<target>.spec.toml --agent-cmd "<repair_cmd>" --max-iters 5 --out .agents/receipts/<target>.proof.json --json
   ```
3. **Infer Draft Spec or Explain Existing Spec Before Asking Human to Sign:**
   ```bash
   # Read-only draft contract inference for human review (AI may NEVER write to .agents/specs/**)
   cellproof infer-spec <entry_file> --json
   cellproof explain-spec .agents/specs/<target>.spec.toml
   ```
4. **Verify Source (+ Optional Compiled Binary / Zero-Manual-Proof `--v4-auto`):**
   ```bash
   cellproof verify <entry_file> \
     --spec .agents/specs/<target>.spec.toml \
     --lock .agents/specs/spec.lock \
     --pubkey .cellproof/maintainer.pub \
     --strict-spec \
     [--binary dist/linux-x64/libtarget.so] \
     [--v4-auto] \
     --out .agents/receipts/<target>.proof.json \
     --json
   ```
5. **Dual-Mode Cross-Compile, Verify & Ed25519-Sign PCE (`fast-native` Zero-LLVM vs `max-opt` LLVM):**
   ```bash
   # Fast/Native Zero-LLVM Tier-2 build (zig -fno-llvm, cranelift, tcc, qbe) + B1/B2 verification
   cellproof build <entry_file> --mode fast-native --spec .agents/specs/<target>.spec.toml --json

   # Max-Optimization cross-platform release + Ed25519 CPRF v2 PCE signing
   cellproof build <entry_file> --mode max-opt --all-platforms --spec .agents/specs/<target>.spec.toml --sign --out .agents/receipts/<target>.proof.json --json
   ```
   On minimal CellOS nodes, offload `max-opt` compilation + verification over `CPW1`:
   ```bash
   cellproof build <entry_file> --mode max-opt --target windows-x64 --runner daemon --watch-dir /var/run/cellproof --json
   ```
6. **Sign & Verify `CPRF` v2 Proof-Carrying Executables (CellOS ELF Loader Exec Gate):**
   ```bash
   cellproof sign-bin dist/linux-x64/app [--receipt .agents/receipts/<target>.proof.json] --json
   cellproof verify-bin dist/linux-x64/app --pubkey .cellproof/maintainer.pub --require V3 --json
   ```
7. **Portable Zero-LLVM Toolchain Pack Manager (Desktop & Air-Gapped CellOS Tier-2):**
   ```bash
   cellproof toolchain install --zero-llvm --dry-run --json
   cellproof toolchain pack ./zero-llvm-bins --out cellproof-zero-llvm.tar.gz --json
   cellproof toolchain install --zero-llvm --bundle cellproof-zero-llvm.tar.gz --sha256 <digest> [--cellos-system]
   ```
8. **Inspect Any Binary (`ELF64` / `PE32+` / `Mach-O 64`):**
   ```bash
   cellproof inspect-bin dist/windows-x64/app.exe --spec .agents/specs/<target>.spec.toml --json
   ```
9. **Freshness & Embedded `CPRF` v1/v2 Check:**
   ```bash
   cellproof receipt .agents/receipts/<target>.proof.json --lock .agents/specs/spec.lock --pubkey .cellproof/maintainer.pub --require V2
   cellproof receipt dist/windows-x64/app.exe --pubkey .cellproof/maintainer.pub --require V3
   ```
10. **Install Agent/OS Integrations (`CellOS`, `Haily`, `Omy`, `Claude`, `OpenCode`, `Cursor`, `Codex`, `Antigravity`):**
   ```bash
   cellproof agent install --target all
   ```
