#!/usr/bin/env bash
# Thin compatibility wrapper delegating to the cross-platform Rust-native `cellproof gate stop`.
set -euo pipefail
exec "${CELLPROOF_BIN:-cellproof}" gate stop \
  --root "${CELLPROOF_PROJECT_ROOT:-.}" \
  --require "${CELLPROOF_MIN_ASSURANCE:-V2}"
