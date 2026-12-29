# CellOS / Haily Reference Verification Suite (`examples/cellos-reference`)

End-to-end 4-language formal verification reference workspace exercising CellProof `v0.13.0`:

- **`src/cspace.rs`** (Rust): `CapRights` struct attenuation (`{ rights: u64, badge: u64 }`)
- **`src/charge_journal.c`** (C): mutable pointer `*mut u64` quota debit with pre/post `old(balance)`
- **`src/frame_guard.zig`** (Zig): `CPW1` frame kind classifier with exhaustive `switch`
- **`src/policy_monty.py`** (Python Monty): AI agent tool-call risk policy

All 4 specifications in `.agents/specs/` are cryptographically pinned and Ed25519-signed in
`.agents/specs/spec.lock` (verified by `.cellproof/maintainer.pub`).

```bash
cellproof check --root examples/cellos-reference -j 4
cellproof doctor --root examples/cellos-reference --json
cellproof check --root examples/cellos-reference --format sarif
cellproof check --root examples/cellos-reference --watch --poll-ms 500
cellproof gate stop --root examples/cellos-reference --require V2
```
