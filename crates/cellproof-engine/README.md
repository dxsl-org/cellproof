# cellproof-engine

[![crates.io](https://img.shields.io/crates/v/cellproof-engine.svg)](https://crates.io/crates/cellproof-engine)
[![docs.rs](https://docs.rs/cellproof-engine/badge.svg)](https://docs.rs/cellproof-engine)

Tier-2 pure Safe-Rust (`std`, zero C/C++ FFI) formal verification, binary audit,
and hybrid cross-compilation engine for **[CellProof](https://github.com/dxsl-org/cellproof)**:

- Cross-platform `CommandRunner` (`LocalSandboxedRunner` with portable CellOS toolchain discovery, path-mapped `WslRunner`, workspace-mounted `ContainerRunner`, and `Cpw1Client` remote daemon)
- Multi-layer binary verification (`B1` PE32+/ELF64/Mach-O 64 all-slice hardening + `B2` automated `x86_64`/`aarch64`/`riscv64` unified 68-bit SMT-LIB2 & built-in Zero-Z3 `cellproof-qfbv-cdcl+rup` `V3` verifier with `.rodata` PC-relative lookup tables + `V4` / `--v4-auto` Lean 4 `CellProofX86` / `CellProofArm64` / `CellProofRiscv64`)
- Hybrid cross-platform compiler (`CrossCompiler`) supporting single-file and multi-file (`Cargo.toml`, `build.zig`, C/C++ dirs) builds targeting Windows, Linux, macOS, and CellOS
- Multi-language source verifiers (built-in offline 6-language `source_qfbv` `V2` verifier with RUP proof checking + Rust Verus/Kani, Zig Zean/Lean 4, C CN/ESBMC, C++ ESBMC, Python CrossHair, optional TypeScript `ts_pure`)
- Deterministic 3-harness differential fuzz suite (`diff_fuzz`) cross-checking `BvSolver`, incremental `CdclSolver` + RUP, and tri-arch lifters
