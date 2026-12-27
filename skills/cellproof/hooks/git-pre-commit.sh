#!/usr/bin/env bash
# Thin compatibility wrapper delegating to the cross-platform Rust-native `cellproof gate pre-commit`.
set -euo pipefail
exec "${CELLPROOF_BIN:-cellproof}" gate pre-commit \
  --root "." \
  --require "${CELLPROOF_MIN_ASSURANCE:-V2}"
