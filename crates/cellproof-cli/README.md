# cellproof

[![crates.io](https://img.shields.io/crates/v/cellproof.svg)](https://crates.io/crates/cellproof)
[![docs.rs](https://docs.rs/cellproof/badge.svg)](https://docs.rs/cellproof)

Standalone pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 C/C++ FFI) formal
verification CLI, anti-cheat **Spec-Guard** (`spec.lock` signed with Argon2id +
Ed25519 or OpenSSH/FIDO2), `CPW1` worker daemon, and optional host-pinned MCP
server (`--features mcp`) built for AI coding agents and critical software.

## Install

```sh
cargo install cellproof
# Or with the optional read-only host-pinned MCP server:
cargo install cellproof --features mcp
```

See the [workspace README](https://github.com/dxsl-org/cellproof) for full CLI
commands, AI agent hooks (Claude Code, Cursor, Codex, Antigravity), and verifier
setup. Extracted from **[Cellos](https://github.com/dxsl-org/cellos)** and part
of the DXSL ecosystem alongside **[Lipos](https://github.com/dxsl-org/lipos)**.
