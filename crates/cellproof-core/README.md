# cellproof-core

[![crates.io](https://img.shields.io/crates/v/cellproof-core.svg)](https://crates.io/crates/cellproof-core)
[![docs.rs](https://docs.rs/cellproof-core/badge.svg)](https://docs.rs/cellproof-core)

Tier-1 `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]` formal verification
core library with **zero default external dependencies**.

- `CPW1` binary wire codec for verification workers
- 6-language anti-cheat lexer & scanner (Rust, Python, C, C++, Zig, TypeScript)
- Sub-millisecond verifiable subset preflight & AST non-vacuity checks
- 64-byte `.note.cellproof` (`CPRF`) ELF note codec & `Spec-Guard` lock verification
- Optional `receipt-json` and `signing` (`Ed25519` / `HMAC-SHA256`) features

Part of **[CellProof](https://github.com/dxsl-org/cellproof)**, extracted from
**[Cellos](https://github.com/dxsl-org/cellos)** and used across the DXSL
ecosystem alongside **[Lipos](https://github.com/dxsl-org/lipos)**.
