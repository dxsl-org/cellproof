# cellproof-engine

[![crates.io](https://img.shields.io/crates/v/cellproof-engine.svg)](https://crates.io/crates/cellproof-engine)
[![docs.rs](https://docs.rs/cellproof-engine/badge.svg)](https://docs.rs/cellproof-engine)

Tier-2 pure Safe-Rust (`std`, zero C/C++ FFI) formal verification, binary audit,
and hybrid cross-compilation engine for **[CellProof](https://github.com/dxsl-org/cellproof)**:

- Cross-platform `CommandRunner` (`LocalSandboxedRunner` with portable CellOS toolchain discovery, path-mapped `WslRunner`, workspace-mounted `ContainerRunner`, and `Cpw1Client` remote daemon)
- Multi-layer binary verification (`B1` PE32+/ELF64/Mach-O 64 hardening + `B2` automated `x86_64`/`aarch64` SMT-LIB2 `QF_BV` verifier & offline ISA simulator + `V4` Lean 4 `CellProofX86` / `CellProofArm64`)
- Hybrid cross-platform compiler (`CrossCompiler`) supporting single-file and multi-file (`Cargo.toml`, `build.zig`, C/C++ dirs) builds targeting Windows, Linux, macOS, and CellOS
- Multi-language source verifiers (Rust Verus/Kani, Zig Zean/Lean 4, C CN/ESBMC, C++ ESBMC, Python CrossHair, optional TypeScript `ts_pure`)
