# cellproof-engine

[![crates.io](https://img.shields.io/crates/v/cellproof-engine.svg)](https://crates.io/crates/cellproof-engine)
[![docs.rs](https://docs.rs/cellproof-engine/badge.svg)](https://docs.rs/cellproof-engine)

Tier-2 pure Safe-Rust (`std`, zero C/C++ FFI) formal verification engine for
**[CellProof](https://github.com/dxsl-org/cellproof)**:

- Cross-platform sandboxed `CommandRunner` (`LocalSandboxedRunner`, `WslRunner`, `ContainerRunner`)
- SMT-LIB2 `z3` non-vacuity and `WeakSpec` mutation sanity gate
- Merkle freshness verification & Lean 4 kernel replay (`lean --trust=0` + `leanchecker`)
- 7 multi-language verifier adapters (Rust/Verus/Kani, Python/CrossHair, C/CN/ESBMC, C++, Zig/Zean, TypeScript, x86-64 ELF64 V4)

Extracted from **[Cellos](https://github.com/dxsl-org/cellos)** and part of the
DXSL open-source ecosystem alongside **[Lipos](https://github.com/dxsl-org/lipos)**.
