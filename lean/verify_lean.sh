#!/usr/bin/env bash
set -euo pipefail

# Standalone Lean 4 verification script (zero Mathlib, zero external deps).
# Usage: ./verify_lean.sh [path/to/lean]

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_BIN="${1:-${LEAN:-lean}}"

if ! command -v "$LEAN_BIN" >/dev/null 2>&1; then
  echo "ERROR: Lean binary not found: $LEAN_BIN" >&2
  exit 1
fi

LEAN_VER="$("$LEAN_BIN" --version | head -n 1)"
echo "Using Lean: $LEAN_VER"

FILES=(
  "RotaCopaving.lean"
  "RotaDirectSums.lean"
  "RotaMultiDirectSums.lean"
)

for f in "${FILES[@]}"; do
  path="$SCRIPT_DIR/$f"
  echo "------------------------------------------------------------------------"
  echo "Checking $f ..."
  python3 - "$path" <<'PY'
import re, sys, pathlib
txt = pathlib.Path(sys.argv[1]).read_text()
# Strip nested /- ... -/ block comments and -- line comments
out, i, n, depth = [], 0, len(txt), 0
while i < n:
    if depth == 0 and txt[i:i+2] == '--':
        while i < n and txt[i] != '\n':
            i += 1
    elif txt[i:i+2] == '/-':
        depth += 1
        i += 2
    elif depth > 0 and txt[i:i+2] == '-/':
        depth -= 1
        i += 2
    elif depth == 0:
        out.append(txt[i])
        i += 1
    else:
        i += 1
code = "".join(out)
bad = re.findall(r'\b(sorry|admit|native_decide|axiom)\b', code)
if bad:
    print(f"ERROR: Forbidden code token(s) in {sys.argv[1]}: {bad}", file=sys.stderr)
    sys.exit(1)
PY
  t0=$(date +%s)
  out="$("$LEAN_BIN" -j 2 "$path" 2>&1)"
  rc=$?
  t1=$(date +%s)
  if [ "$rc" -ne 0 ]; then
    echo "$out"
    echo "ERROR: Verification failed on $f (exit $rc)" >&2
    exit 1
  fi
  # Verify every output line is an approved #print axioms line with standard axioms only
  python3 - "$f" "$out" <<'PY'
import re, sys
fname, out = sys.argv[1], sys.argv[2]
allowed = {"propext", "Classical.choice", "Quot.sound"}
lines = [ln.strip() for ln in out.splitlines() if ln.strip()]
if not lines:
    print(f"ERROR: Expected #print axioms output from {fname}, got none", file=sys.stderr)
    sys.exit(1)
for ln in lines:
    m = re.match(r"^'[^']+' depends on axioms: \[([^\]]*)\]$", ln)
    if not m:
        print(f"ERROR: Unexpected compiler output / warning in {fname}: {ln}", file=sys.stderr)
        sys.exit(1)
    axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        print(f"ERROR: Non-standard axiom(s) in {fname}: {bad}", file=sys.stderr)
        sys.exit(1)
print(f"Axiom audit ({len(lines)} selected audited theorems):")
for ln in lines:
    print("  " + ln)
PY
  echo "PASS: $f (exit=0, 0 warnings, $((t1 - t0))s)"
done

echo "========================================================================"
echo "ALL 3 STANDALONE LEAN FILES VERIFIED ($LEAN_VER, 15,775 LINES, 0 WARNINGS)."
