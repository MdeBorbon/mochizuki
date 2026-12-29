#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Source hygiene only. Review theorem types and the printed axiom lists as well.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide)([^[:alnum:]_]|$)' \
    Mochizuki.lean $(find Mochizuki Tests -name '*.lean' -print); then
  echo 'Remove placeholders or untrusted shortcuts.' >&2
  exit 1
fi
# Keep every source module reachable from the root.
for f in $(find Mochizuki -name '*.lean'); do
  name="${f%.lean}"
  grep -Fxq "public import ${name//\//.}" Mochizuki.lean || {
    echo "Add $f to Mochizuki.lean" >&2
    exit 1
  }
done
lake build
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Tests/Check.lean | tee "$log"
python3 - "$log" <<'PY'
import pathlib, re, sys
out = pathlib.Path(sys.argv[1]).read_text()
checks = re.findall(r"^#print axioms (\S+)", pathlib.Path("Tests/Check.lean").read_text(), re.M)
if not checks:
    sys.exit("Missing axiom checks")
for decl in checks:
    if f"'{decl}' does not depend on any axioms" in out:
        continue
    match = re.search(r"'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", out)
    if not match:
        sys.exit(f"Cannot verify axiom report for {decl}")
    extra = {x.strip() for x in match[1].split(",")} - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        sys.exit(f"{decl} uses extra axioms {extra}")
PY
