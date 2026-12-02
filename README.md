# Deterministic Circulant Decompositions, Multi-Summand Direct Sums, Rank-5 Graphic Matroids, and an Integral Plücker Identity for Rota's Basis Conjecture

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026  
**MSC 2020:** Primary `05B35`; Secondary `05B15`, `05C05`, `13A50`, `14M15`, `68V20`

## Overview

This repository accompanies the preprint [`paper/paper.pdf`](paper/paper.pdf) and provides a complete, self-contained verification suite covering all three main results on Rota's Basis Conjecture (1989), organized into three explicitly separated verification tiers:

1. **Tier 1 — End-to-End Standalone Lean 4 Formal Proofs (`15,775` lines across 3 self-contained files, `480` top-level theorem declarations, compatible with Lean 4.35.0 and 4.34.1, zero Mathlib, zero `sorry`, zero `native_decide`, standard core axioms only):**
   - **Multi-Matroid Copaving Rota ($n \ge 3$) & Sharpness ($n = 2$):** `RotaCopaving.lean` (`3,151` lines) proves Rota's Basis Conjecture for $n$ distinct loopless copaving matroids of rank $n \ge 3$ on $\mathrm{Fin}(n) \times \mathrm{Fin}(n)$ (`rota_multi_copaving`, requiring only pairwise disjoint rows of size $n$, without even assuming the rows are bases), for any single copaving matroid whose rows are bases at all $n \ge 1$ (`rota_copaving_all_n`), and formalizes the Geelen–Humphries (2006) two-matroid sharpness counterexample at $n = 2$ (`rota_multi_copaving_n2_sharp`).
   - **All-$m$ Deterministic Ghost-Hall Copaving Circulants, Rank-1/2 Circulants, & Multi-Summand Direct Sums:** `RotaDirectSums.lean` (`5,568` lines) and `RotaMultiDirectSums.lean` (`7,056` lines) prove zero-row-relabeling $r$-regular circulant decompositions for all loopless copaving matroids ($r \ge 3$, $m \ge r + 1$, via cyclic $(r-1)$-interval packing for $r + 1 \le m \le 2r - 1$ and the deterministic Ghost-Hall algorithm for all $m \ge 2r$, again requiring only disjoint rows of size $r$), all transversal matroids ($1 \le r \le m$), all rank-1 ($m \ge 1$) and arbitrary rank-2 ($m \ge 2$) matroids (whose rows are bases), universal direct-sum closure (`hasCirculantDecomp_directSumRect`), arbitrary unequal-rank $C_1 \oplus C_2$ (`rota_direct_sum_unequal_copaving`), and arbitrary finite multi-summand direct sums $M_1 \oplus \cdots \oplus M_k$ (`rota_direct_sum_multi`), covering all sparse paving matroids and the disjoint-grid direct-sum theorems for disconnected rank-5 partitions $2{+}2{+}1$, $2{+}1{+}1{+}1$, $1^5$. *(Hypothesis precision: standalone loopless copaving theorems only require disjoint rows of size $r$, whereas transversal, rank-1, and rank-2 summands require disjoint basis rows. Neither transversal matroids nor paving/copaving matroids of rank $r \ge 3$ are closed under parallel extension—doubling each point of $U_{2,3}$ breaks rank-2 transversal presentation—so our transversal, copaving, and sparse-paving theorems apply on disjoint-row grids `Matroid (m * r) r`, whereas graphic and rank-1/rank-2 matroids are closed under parallel extension and therefore extend automatically to arbitrary overlapping multisets of bases.)*

2. **Tier 2 — Audited Exhaustive C++20 Verification for ALL Rank-5 Graphic Matroids ($n = 5$):**
   - Covers every finite multigraph of graphic rank $5$ (connected or disconnected, arbitrary parallel edges, all $p(5) = 7$ partitions of $5$):
     - Partition $5$ (connected $K_6$): `k6_graphic_exact.cpp` runs an $S_6 \times \mathrm{Aut}(T_0)$ covering enumeration with repetitions checking `79,803,581,348` $5$-multisets across all $6$ unlabeled spanning-tree orbits (covering all `42,645,551,113` distinct $S_6$-orbits, `FAILED = 0`), with the $\deg_G(v) = 5$ leaf reduction (`13,737,751,377` skipped) proved via the exact $K_5$ circulant result.
     - Partition $4{+}1$ (and $K_6$ leaf reduction): `k5_circulant_exact.cpp` runs an $S_5 \times \mathrm{Aut}(T_0)$ covering enumeration with repetitions checking `47,005,875` $5$-multisets of spanning trees of $K_5$ on the $4$-regular circulant (covering all `2,297,266` distinct $S_5$-orbits, `FAILED = 0`, plus `1,110,375` $K_5$ rank-4 litmus, `FAILED = 0`).
     - Partitions $3{+}2$ and $3{+}1{+}1$: `k4_circulant_exact.cpp` checks all $16^5 = 1{,}048{,}576$ *ordered* $5$-tuples of spanning trees of $K_4$ on the exact $3$-regular circulant ($m = 5, r = 3$, zero row relabeling, `FAILED = 0`), composed via Lean-verified `hasCirculantDecomp_directSumRect`.
     - Partitions $2{+}2{+}1$, $2{+}1{+}1{+}1$, $1^5$: the component-transport reduction onto the disjoint direct-sum grid is given in Section 4 of the paper, and the resulting grid theorems are formally verified in Lean 4 (`rota_direct_sum_multi`).
     - Independent 3-part audit (`audit_k6_primitives.cpp`): verifies `has_matching_5` vs 120-perm brute force (`400,000/400,000`), `forest4_cut` on all `1,080` 4-edge forests of $K_6$ × 15 edges (`100%`), and orbit-reduction completeness on $K_4$ (`15,504/15,504`, `0` missed).

3. **Tier 3 — Exact Zero-Randomness Symbolic Algebra over $\mathbb{Z}[\mathrm{Gr}(3, 9)]$ (Odd $n = 3$):**
   - `verify_2T_symbolic.py` constructs the explicit Bézout combination $L$ of $13{,}176$ pure-rainbow Plücker monomials (all verified divisible by a rainbow 3-basis product $D(P)$), verifies that $L$ lies inside the $174$-generator primitive lattice $\Lambda = \mathrm{span}_{\mathbb{Z}}\{P_M / g_M\}$ as an exact integer combination of `65` of the `93` distinct-up-to-sign primitive $S_3^3$-orbit sums (`0` unmatched monomials), and certifies $2 \cdot (\det B_0 \det B_1 \det B_2)^3 \in I_{\mathrm{rainbow}}(\mathbb{Z}[\mathrm{Gr}(3, 9)])$ to exact remainder `0` in `856,632` integral Grassmann–Plücker straightening steps (`7.7s`), giving an explicit algebraic proof of Rota's Basis Conjecture at odd $n = 3$ over every field of characteristic $\neq 2$.
   - `check_deg3_sharpness.py` performs exact polynomial-coefficient Gaussian elimination on the normalized slice $B_0 = I_3$ of $\{\det B_0 \neq 0\}$ (zero random point evaluations), certifying exact polynomial ranks without/with the target of `9/10` at degree 2 modulo `1000003` (`49` $S_3^3$-invariant generators), `29/30` at degree 3 modulo `2` (`174` primitive generators $P_M / g_M$, proving $T \notin \mathrm{im}(\Lambda \to R/2R)$ for $R = \mathbb{Z}[\mathrm{Gr}(3,9)]$ and hence $T \notin \Lambda$, establishing sharpness of the constant `2` within this primitive lattice $\Lambda$), and `40/40` at degree 3 modulo `3`.

## Repository Structure

```text
.
├── LICENSE
├── README.md
├── paper/
│   ├── paper.tex                      # Full amsart 11pt LaTeX source
│   ├── paper.bib                      # Bibliography
│   ├── paper.bbl                      # Compiled bibliography
│   └── paper.pdf                      # Compiled 18-page preprint
├── lean/
│   ├── RotaCopaving.lean              # 3,151 lines, 118 theorems (4 selected in #print axioms)
│   ├── RotaDirectSums.lean            # 5,568 lines, 160 theorems (5 selected in #print axioms)
│   ├── RotaMultiDirectSums.lean       # 7,056 lines, 202 theorems (10 selected in #print axioms)
│   └── verify_lean.sh                 # Standalone Lean 4 audit script
└── verifier/
    ├── k6_graphic_exact.cpp           # Exhaustive K_6 (79.80B covering cases, OpenMP)
    ├── k5_circulant_exact.cpp         # Exhaustive K_5 m=5,r=4 circulant (47.01M covering cases)
    ├── k4_circulant_exact.cpp         # Exhaustive K_4 m=5,r=3 ordered circulant (1,048,576 cases)
    ├── audit_k6_primitives.cpp        # 3-part primitive & orbit-completeness audit
    ├── verify_2T_symbolic.py          # Exact Z[Gr(3,9)] Plucker straightening & 65-orbit lattice proof
    ├── check_deg3_sharpness.py        # Exact slice B_0=I polynomial-rank sharpness checks
    ├── run_fast_audits.sh             # One-command local audit runner (< 25s; compiles k5/k6 with -Werror without -fopenmp)
    ├── VERIFICATION_SUMMARY.md        # Complete live verification record
    └── SHA256SUMS.txt                 # SHA-256 integrity manifest
```

## Quickstart Verification

### 1. Verify All 15,775 Lines of Standalone Lean 4 Proofs

No Mathlib or external Lean packages are required. Compatible with both Lean 4.35.0 and Lean 4.34.1. With `lean` on your `PATH` (or passed as an argument):

```bash
./lean/verify_lean.sh
```

### 2. Run Fast Local C++20 and Exact Symbolic Python Audits (< 25 seconds)

```bash
./verifier/run_fast_audits.sh
```

### 3. Reproduce Full Multi-Core $K_5$ and $K_6$ Exhaustive Verifications (OpenMP)

```bash
g++ -O3 -std=c++20 -fopenmp verifier/k5_circulant_exact.cpp -o k5_circulant_exact
./k5_circulant_exact 12

g++ -O3 -std=c++20 -fopenmp verifier/k6_graphic_exact.cpp -o k6_graphic_exact
./k6_graphic_exact 0 5 12
```

### 4. Verify SHA-256 Checksums

```bash
shasum -a 256 -c verifier/SHA256SUMS.txt
```

### 5. Rebuild the Preprint PDF

```bash
cd paper
pdflatex paper.tex && bibtex paper && pdflatex paper.tex && pdflatex paper.tex
```

## License

MIT License (see [`LICENSE`](LICENSE)).
