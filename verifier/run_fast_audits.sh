#!/usr/bin/env bash
set -euo pipefail

# Run all fast local C++20 and Python symbolic audits (< 30 seconds total).
# For the full multi-core K_5 (47.0M) and K_6 (79.80B) exhaustive runs,
# compile k5_circulant_exact.cpp and k6_graphic_exact.cpp with -fopenmp.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CXX="${CXX:-c++}"
PY="${PYTHON:-python3}"

BUILD_DIR="$(mktemp -d)"
trap 'rm -rf "$BUILD_DIR"' EXIT

echo "=== 1/4: Primitive & Orbit-Reduction Completeness Audit (audit_k6_primitives.cpp) ==="
"$CXX" -O3 -std=c++20 "$SCRIPT_DIR/audit_k6_primitives.cpp" -o "$BUILD_DIR/audit_k6_primitives"
"$BUILD_DIR/audit_k6_primitives"

echo "=== 2/4: Exact K_4 (m=5, r=3) Ordered Circulant Verification (k4_circulant_exact.cpp) ==="
"$CXX" -O3 -std=c++20 "$SCRIPT_DIR/k4_circulant_exact.cpp" -o "$BUILD_DIR/k4_circulant_exact"
"$BUILD_DIR/k4_circulant_exact"

echo "=== 3/4: Exact Symbolic Plucker Proof in Z[Gr(3, 9)] (verify_2T_symbolic.py) ==="
"$PY" "$SCRIPT_DIR/verify_2T_symbolic.py"

echo "=== 4/4: Degree-2 & Characteristic-2/3 Sharpness Checks (check_deg3_sharpness.py) ==="
"$PY" "$SCRIPT_DIR/check_deg3_sharpness.py"

echo "=== Compile Check: k5_circulant_exact.cpp & k6_graphic_exact.cpp (without -fopenmp; add -fopenmp for multi-core runs) ==="
"$CXX" -O3 -std=c++20 -Wall -Wextra -Werror "$SCRIPT_DIR/k5_circulant_exact.cpp" -o "$BUILD_DIR/k5_circulant_exact"
"$CXX" -O3 -std=c++20 -Wall -Wextra -Werror "$SCRIPT_DIR/k6_graphic_exact.cpp" -o "$BUILD_DIR/k6_graphic_exact"
echo "COMPILE CHECK PASS (-Wall -Wextra -Werror, without -fopenmp)."
echo "========================================================================"
echo "ALL FAST VERIFICATION AUDITS PASSED."
