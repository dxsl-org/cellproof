# cellproof

[![crates.io](https://img.shields.io/crates/v/cellproof.svg)](https://crates.io/crates/cellproof)
[![docs.rs](https://docs.rs/cellproof/badge.svg)](https://docs.rs/cellproof)

Standalone pure Safe-Rust (`#![forbid(unsafe_code)]`, 0 C/C++ FFI, MSRV 1.89) formal
verification CLI, multi-format binary auditor (`ELF64` / `PE32+` / `Mach-O 64`),
RUP-verified offline `V2`/`V3` engine, hybrid cross-platform compiler (`build --all-platforms`),
`M-of-N` quorum co-signing (`lock-spec --cosign`, `revoke-key`), workspace `doctor`,
Rust-native Spec-Guard gates (`gate`), universal agent installer (`agent install` for
CellOS, Haily, Omy, Claude Code, OpenCode, Cursor, Codex, Antigravity), `CPW1` worker
daemon, and optional host-pinned MCP server (`--features mcp`).

## Install

```sh
cargo install cellproof
# Or with the optional read-only host-pinned MCP server:
cargo install cellproof --features mcp
```

See the [workspace README](https://github.com/dxsl-org/cellproof) and
[v0.2 architecture](https://github.com/dxsl-org/cellproof/blob/main/docs/architecture-v0.2.md)
for full usage.
