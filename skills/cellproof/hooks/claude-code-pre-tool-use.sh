#!/usr/bin/env bash
# Thin compatibility wrapper delegating to the cross-platform Rust-native `cellproof gate pre-tool`.
set -euo pipefail
exec "${CELLPROOF_BIN:-cellproof}" gate pre-tool
