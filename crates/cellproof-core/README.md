# cellproof-core

[![crates.io](https://img.shields.io/crates/v/cellproof-core.svg)](https://crates.io/crates/cellproof-core)
[![docs.rs](https://docs.rs/cellproof-core/badge.svg)](https://docs.rs/cellproof-core)

Tier-1 `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]` formal verification and
binary attestation core library with **zero default external dependencies**.

- `CPW1` binary wire codec for verification (`SubmitJob`/`JobReply`) and remote cross-build (`SubmitBuildJob`/`BuildReply`) workers
- Multi-format binary parser & hardening inspector (`ELF64`, `PE32+`/COFF, `Mach-O 64` + Universal Fat) across `x86_64`, `aarch64`, and `riscv64`
- Native ELF64 `.note.cellproof` (`CPRF`) section writer + universal `CPRFTLR1` trailer codec
- Multi-language anti-cheat lexer, verifiable subset gates, AST non-vacuity, and `SignedSpecLock` (`Ed25519` / `HMAC-SHA256`)

Part of **[CellProof](https://github.com/dxsl-org/cellproof)**, built for
**[CellOS](https://github.com/dxsl-org/cellos)**, **Haily**, **Omy**, and universal AI agents.
