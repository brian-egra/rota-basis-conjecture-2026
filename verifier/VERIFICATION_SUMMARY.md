# Verification Summary

**Date:** December 2026  
**Author:** Brian Daley (`brian@egra.ai`)

This document records the exact, live verification outputs obtained from the
staged files in this repository.

---

## 1. Standalone Lean 4 Formal Verification (`./lean/verify_lean.sh`)

- **Recorded Compiler:** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` (using standard core `eq_of_beq`, also compatible with Lean 4.34.1 without modification).
- **Dependencies:** Core `Init` only (zero Mathlib, zero external packages).
- **Forbidden-token audit:** `0` occurrences of `sorry`, `admit`, `native_decide`, or `axiom` in stripped code across all three self-contained files (`15,775` lines, `480` top-level theorem declarations total, including shared combinatorics headers).
- **Compilation (`lean -j 2`):** `exit = 0`, `0` warnings across all three files (`41s` total); all `480` top-level theorem declarations depend only on `[propext, Classical.choice, Quot.sound]`.

```text
------------------------------------------------------------------------
Checking RotaCopaving.lean ...
Axiom audit (4 selected audited theorems):
  'RotaCopaving.Matroid.copaving_circuit_union_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaCopaving.rota_multi_copaving' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaCopaving.rota_copaving_all_n' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaCopaving.rota_multi_copaving_n2_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS: RotaCopaving.lean (exit=0, 0 warnings, 4s)
------------------------------------------------------------------------
Checking RotaDirectSums.lean ...
Axiom audit (5 selected audited theorems):
  'RotaDirectSums.rota_transversal_circulant' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaDirectSums.rota_copaving_circulant_core' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaDirectSums.rota_copaving_circulant' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaDirectSums.rota_direct_sum_transversal_copaving' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaDirectSums.rota_direct_sum_equal_copaving' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS: RotaDirectSums.lean (exit=0, 0 warnings, 16s)
------------------------------------------------------------------------
Checking RotaMultiDirectSums.lean ...
Axiom audit (10 selected audited theorems):
  'RotaMultiDirectSums.exists_perm_avoiding_option' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.copaving_unique_dep_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.rota_copaving_circulant_ge_2r' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.rota_copaving_circulant_all_m' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.rota_rank1_circulant' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.rota_rank2_circulant' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.hasCirculantDecomp_directSumRect' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.rota_direct_sum_unequal_copaving' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.CircSummand.hasCirculantDecomp' depends on axioms: [propext, Classical.choice, Quot.sound]
  'RotaMultiDirectSums.rota_direct_sum_multi' depends on axioms: [propext, Classical.choice, Quot.sound]
PASS: RotaMultiDirectSums.lean (exit=0, 0 warnings, 21s)
========================================================================
ALL 3 STANDALONE LEAN FILES VERIFIED (Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release), 15,775 LINES, 0 WARNINGS).
```

---

## 2. Fast Local C++20 and Exact Symbolic Python Audits (`./verifier/run_fast_audits.sh`)

```text
=== 1/4: Primitive & Orbit-Reduction Completeness Audit (audit_k6_primitives.cpp) ===
[AUDIT 1] has_matching_5 vs 120-perm brute force: 400,000/400,000 EXACT MATCH!
[AUDIT 2] K_6 forest4_cut on all 1080 4-edge forests x 15 edges: 100% EXACT MATCH (1296 trees)!
[AUDIT 3] Orbit-reduction completeness check on K_4 (all 15504 5-multisets): 0 MISSED (100% COMPLETE)!
=== 2/4: Exact K_4 (m=5, r=3) Ordered Circulant Verification (k4_circulant_exact.cpp) ===
[EXACT K_4 m=5,r=3 ORDERED CIRCULANT (ZERO RELABELING)] checked=1048576 failed=0 time=0.0315294s
=== 3/4: Exact Symbolic Plucker Proof in Z[Gr(3, 9)] (verify_2T_symbolic.py) ===
2*T Bezout LHS nonzero Plucker monomials = 13176, ALL in I_rainbow = True
2*T Bezout LHS in primitive 174-generator lattice: 65 distinct primitive orbit sums (of 93 distinct orbits), 0 unmatched monomials
SYMBOLIC PLUCKER PROOF OF 2*(det B0 det B1 det B2)^3 in I_rainbow(Z[Gr(3,9)]):
  steps=856632, time=7.67s, REMAINDER=0
=== 4/4: Degree-2 & Characteristic-2/3 Sharpness Checks (check_deg3_sharpness.py) ===
[DEG-2 EXACT CHART B_0=I mod 1000003] generators=49, rank_without=9, rank_with=10, T_deg2_in_span=False (0.25s)
[DEG-3 GENERATORS] total_M=1152, diag_reps=186, nonzero_primitive=174
[DEG-3 EXACT CHART B_0=I mod 2] rank_without=29, rank_with=30, T_in_F2_span=False
[DEG-3 EXACT CHART B_0=I mod 3] rank_without=40, rank_with=40, T_in_F3_span=True (7.64s)
ALL EXACT POLYNOMIAL-COEFFICIENT SHARPNESS CHECKS PASSED.
=== Compile Check: k5_circulant_exact.cpp & k6_graphic_exact.cpp (without -fopenmp; add -fopenmp for multi-core runs) ===
COMPILE CHECK PASS (-Wall -Wextra -Werror, without -fopenmp).
========================================================================
ALL FAST VERIFICATION AUDITS PASSED.
```

---

## 3. Full OpenMP Exhaustive Rank-5 Graphic Verifications (`k5_circulant_exact.cpp`, `k6_graphic_exact.cpp`)

Compiled with `g++ -O3 -std=c++20 -fopenmp -Wall -Wextra` (`0` warnings) and
executed end-to-end on `12` CPU threads:

### `k5_circulant_exact 12`

```text
K_5 spanning trees: 125
Unlabeled trees on K_5: 3
[LITMUS K_5 n=4 GRAPHIC] checked=1110375 failed=0 time=0.0259372s
  T0=0 (|Aut|=24, rep_t1=9)... done (+3000375, failed=0, t=0.180177s)
  T0=1 (|Aut|=2, rep_t1=67)... done (+22336125, failed=0, t=0.806005s)
  T0=6 (|Aut|=2, rep_t1=65)... done (+21669375, failed=0, t=1.35852s)
[EXACT K_5 m=5,r=4 CIRCULANT] checked=47005875 failed=0 time=1.35854s
```

### `k6_graphic_exact 0 5 12`

```text
Running Orbit 0 (t0=0, |Aut|=120, M=1296, Aut-orbits=20, tasks=17681, threads=12)... DONE: checked=3407671116 (deg5_skip=1096411744, fb=9402194, FAIL=0) in 17.3256s (196.684M/s)
Running Orbit 1 (t0=6, |Aut|=8, M=1290, Aut-orbits=187, tasks=127172, threads=12)... DONE: checked=19386684768 (deg5_skip=4301396023, fb=27730821, FAIL=0) in 96.0083s (201.927M/s)
Running Orbit 2 (t0=96, |Aut|=6, M=1200, Aut-orbits=226, tasks=148628, threads=12)... DONE: checked=20239886317 (deg5_skip=4126024436, fb=34383050, FAIL=0) in 71.355s (283.651M/s)
Running Orbit 3 (t0=216, |Aut|=2, M=1080, Aut-orbits=552, tasks=304073, threads=12)... DONE: checked=30564167840 (deg5_skip=3670510608, fb=27066918, FAIL=0) in 104.108s (293.58M/s)
Running Orbit 4 (t0=576, |Aut|=2, M=720, Aut-orbits=364, tasks=132360, threads=12)... DONE: checked=5827044028 (deg5_skip=533161698, fb=5990285, FAIL=0) in 25.4269s (229.168M/s)
Running Orbit 5 (t0=936, |Aut|=2, M=360, Aut-orbits=192, tasks=34510, threads=12)... DONE: checked=378127279 (deg5_skip=10246868, fb=84541, FAIL=0) in 1.36886s (276.234M/s)
============================================================
[K_6 EXACT SUMMARY orbits 0..5] checked=79803581348 deg5_skip=13737751377 fb=104657809 FAIL=0 time=315.6s
```

---

## 4. Manuscript & Integrity Checks

- `paper/paper.pdf`: 18 pages (`amsart`, `11pt`), `0` LaTeX/BibTeX errors, `0` warnings, `0` overfull/underfull boxes, blank PDF `Creator` and `Producer` metadata.
- `shasum -a 256 -c verifier/SHA256SUMS.txt`: `100% OK`.
