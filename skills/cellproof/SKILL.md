---
name: cellproof
description: CLI-first formal verification, multi-format binary verification (ELF64 / PE32+ / Mach-O 64), hybrid cross-platform compiler, and universal Spec-Guard for Rust, Zig, C, C++, and Python (plus optional TypeScript).
---

# CellProof v0.2 — Universal OS & AI Coding Agent Skill

Use the single cross-platform `cellproof` binary during your implementation, compilation, and CEGIS self-repair loop across Linux, macOS, Windows, and CellOS.

## Hard Rules (Non-Negotiable)
1. **Spec-Guard:** NEVER edit files under `.agents/specs/**`, `.cellproof/**`, `.git/hooks/**`, `.claude/**`, `.omy/**`, `.opencode/**`, or `.cursor/**`. Specs are authored/approved and cryptographically signed by a human via `cellproof lock-spec --sign`.
2. **Zero Cheating:** NEVER insert `sorry`, `admit`, `axiom`, `verifier::admit`, `verifier::external_body`, `kani::assume(false)`, `__ESBMC_assume(0)`, `# crosshair: off`, `@setRuntimeSafety(false)`, `@ts-ignore`, or `as any`.
3. **Language & Binary Scope:**
   - **Compiled (`rust`, `zig`, `c`, `cpp`):** Verify both source code AND compiled binaries (`B1` PE32+/ELF64/Mach-O 64 hardening + `B2` automated SMT `QF_BV` + `V4` Lean 4) with embedded `CPRF` proof notes.
   - **Interpreted / Source-Only (`python`, optional `typescript`):** Source verification only (`V2`); never invoke binary build or `inspect-bin` on Python/TypeScript.
4. **Independent Gate:** Your work is not done until `cellproof gate stop` and `cellproof gate pre-commit` pass against the committed `.cellproof/maintainer.pub`.

## CEGIS & Cross-Build Workflow
1. **Fast Preflight (`< 1 ms`, zero solver):**
   ```bash
   cellproof scan --json <changed_files...>
   ```
2. **Explain Spec Before Asking Human to Sign:**
   ```bash
   cellproof explain-spec .agents/specs/<target>.spec.toml
   ```
3. **Verify Source (+ Optional Compiled Binary):**
   ```bash
   cellproof verify <entry_file> \
     --spec .agents/specs/<target>.spec.toml \
     --lock .agents/specs/spec.lock \
     --pubkey .cellproof/maintainer.pub \
     --strict-spec \
     [--binary dist/linux-x64/libtarget.so] \
     --out .agents/receipts/<target>.proof.json \
     --json
   ```
4. **Dual-Mode Cross-Compile & Binary-Verify (`fast-native` Zero-LLVM vs `max-opt` LLVM):**
   ```bash
   # Fast/Native Zero-LLVM Tier-2 build (zig -fno-llvm, cranelift, tcc, qbe) + B1/B2 verification
   cellproof build <entry_file> --mode fast-native --spec .agents/specs/<target>.spec.toml --json

   # Max-Optimization cross-platform release (Windows / Linux / macOS)
   cellproof build <entry_file> --mode max-opt --all-platforms --spec .agents/specs/<target>.spec.toml --out .agents/receipts/<target>.proof.json --json
   ```
   On minimal CellOS nodes, offload `max-opt` compilation + verification over `CPW1`:
   ```bash
   cellproof build <entry_file> --mode max-opt --target windows-x64 --runner daemon --watch-dir /var/run/cellproof --json
   ```
5. **Inspect Any Binary (`ELF64` / `PE32+` / `Mach-O 64`):**
   ```bash
   cellproof inspect-bin dist/windows-x64/app.exe --spec .agents/specs/<target>.spec.toml --json
   ```
6. **Freshness & Embedded `CPRF` Check:**
   ```bash
   cellproof receipt .agents/receipts/<target>.proof.json --lock .agents/specs/spec.lock --pubkey .cellproof/maintainer.pub --require V2
   cellproof receipt dist/windows-x64/app.exe --require V1
   ```
7. **Install Agent/OS Integrations (`CellOS`, `Haily`, `Omy`, `Claude`, `OpenCode`, `Cursor`, `Codex`, `Antigravity`):**
   ```bash
   cellproof agent install --target all
   ```
