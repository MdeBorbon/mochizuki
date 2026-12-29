#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Source hygiene only. Review theorem types and the printed axiom lists as well.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' \
    Mochizuki.lean $(find Mochizuki Tests -name '*.lean' -print); then
  echo 'Remove placeholders or untrusted shortcuts.' >&2
  exit 1
fi
lake build
lake env lean Tests/Check.lean
