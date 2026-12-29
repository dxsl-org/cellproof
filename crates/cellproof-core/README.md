# cellproof-core

[![crates.io](https://img.shields.io/crates/v/cellproof-core.svg)](https://crates.io/crates/cellproof-core)
[![docs.rs](https://docs.rs/cellproof-core/badge.svg)](https://docs.rs/cellproof-core)

Tier-1 `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]` formal verification and
binary attestation core library with **zero default external dependencies**.

- `CPW1` binary wire codec with full-payload HMAC-SHA256 authentication for verification (`SubmitJob`/`JobReply`) and remote cross-build (`SubmitBuildJob`/`BuildReply`) workers
- Independent `#![no_std]` 0-dep RUP UNSAT proof checker (`cellproof_core::rup::verify_rup_unsat`)
- Multi-format binary parser & hardening inspector (`ELF64`, `PE32+`/COFF, `Mach-O 64` + all-slice Universal/Fat Mach-O) across `x86_64`, `aarch64`, and `riscv64`
- Native ELF64 `.note.cellproof` (`CPRF` v1) + Ed25519-signed `CPRF` v2 PCE (`pce::verify_pce_at_exec_with_revocation`)
- Multi-language anti-cheat lexer, verifiable subset gates, Spec Language v2 AST (`wrap64`/`wrapping_*`), and `SignedSpecLock` with `M-of-N` quorum co-signing (`# cosig_ed25519:`) & Key Revocation Lists (`KeyPolicy`)

Part of **[CellProof](https://github.com/dxsl-org/cellproof)**, built for
**[CellOS](https://github.com/dxsl-org/cellos)**, **Haily**, **Omy**, and universal AI agents.
