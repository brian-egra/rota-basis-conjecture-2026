#!/usr/bin/env python3
"""
Exact symbolic polynomial-coefficient sharpness checks on the normalized slice
B_0 = I_3 of the Zariski-dense open set {det B_0 != 0} for the odd n = 3
bracket Nullstellensatz (ZERO random point evaluations!):

Because every generator and target power T_1^d = (det B_0 det B_1 det B_2)^d is
SL_3-invariant of homogeneous weight 3*d in (v_0, ..., v_8), two polynomials in
the span agree identically in k[x_{ij}] if and only if they agree on the
Zariski-dense open set {det B_0 != 0}, which by determinant equivariance
F(B_0, B_1, B_2) = (det B_0)^{3d} F(I_3, B_0^{-1} B_1, B_0^{-1} B_2) holds if
and only if their exact expansions on the normalized slice B_0 = I_3 agree as
polynomials in the 18 entries of (B_1, B_2) over k.

Verified exact polynomial-space ranks (without / with target):
  1. Degree 2 mod 1000003 (49 S_3^3-invariant orbits of D(P)*M(Q)):
       rank_without = 9,  rank_with = 10  =>  T_1^2 not in span.
  2. Degree 3 mod 2 (174 primitive S_3^3-antisymmetrized pure-rainbow P_M / g_M):
       rank_without = 29, rank_with = 30  =>  T_1^3 not in im(Lambda -> R/2R),
       hence T_1^3 not in Lambda (factor 2 sharp in Lambda).
  3. Degree 3 mod 3 (same 174 primitive generators P_M / g_M):
       rank_without = 40, rank_with = 40  =>  T_1^3 in F_3-span.
"""

import itertools
import math
import time

perms3 = list(itertools.permutations([0, 1, 2]))


def sgn3(p):
    inv = sum(1 for i in range(3) for j in range(i + 1, 3) if p[i] > p[j])
    return 1 if inv % 2 == 0 else -1


def canon_triple(x, y, z):
    s = 1
    if x > y:
        x, y = y, x
        s = -s
    if y > z:
        y, z = z, y
        s = -s
    if x > y:
        x, y = y, x
        s = -s
    return s, (x, y, z)


def sparse_rank_mod(rows_dicts, mod):
    """Exact sparse Gaussian elimination returning the F_mod-rank of row vectors."""
    pivots = {}
    for r in rows_dicts:
        cur = {k: v % mod for k, v in r.items() if v % mod != 0}
        while cur:
            p = min(cur.keys())
            if p in pivots:
                fac = cur[p]
                prow = pivots[p]
                for k, v in prow.items():
                    nv = (cur.get(k, 0) - fac * v) % mod
                    if nv:
                        cur[k] = nv
                    else:
                        cur.pop(k, None)
            else:
                inv = 1 if mod == 2 else pow(cur[p], mod - 2, mod)
                pivots[p] = {k: (v * inv) % mod for k, v in cur.items()}
                break
    return len(pivots)


def det3_poly_chart(a, b, c):
    """
    Exact polynomial expansion of [a, b, c] on the chart B_0 = I_3.
    Each monomial in the 18 entries x_{r, j} (r in 0..2, j in 3..8) has exponent <= 3
    in every variable, encoded bit-packed with 2 bits per variable (36-bit integer).
    """
    cols = (a, b, c)
    out = {}
    for perm in perms3:
        s = sgn3(perm)
        mon = 0
        ok = True
        for row in range(3):
            col = cols[perm[row]]
            if col < 3:
                if col != row:
                    ok = False
                    break
            else:
                v = 3 * (col - 3) + row
                mon += 1 << (2 * v)
        if ok:
            out[mon] = out.get(mon, 0) + s
    return [(m, c) for m, c in out.items() if c != 0]


def mul_poly(p1, p2, mod=None):
    out = {}
    for m1, c1 in p1:
        for m2, c2 in p2:
            m = m1 + m2
            v = out.get(m, 0) + c1 * c2
            if mod is not None:
                v %= mod
            if v:
                out[m] = v
            else:
                out.pop(m, None)
    return list(out.items())


def check_deg2_exact():
    t0 = time.time()
    P = 1000003

    all_parts = []

    def gen_parts(rem, cur):
        if not rem:
            all_parts.append(tuple(cur))
            return
        first = rem[0]
        rest = rem[1:]
        for b, c in itertools.combinations(rest, 2):
            gen_parts([x for x in rest if x != b and x != c], cur + [(first, b, c)])

    gen_parts(list(range(9)), [])
    part_to_idx = {p: i for i, p in enumerate(all_parts)}
    rainbow_idxs = [
        i for i, p in enumerate(all_parts) if all(len({x // 3 for x in trip}) == 3 for trip in p)
    ]

    group = [
        list(p0) + [3 + x for x in p1] + [6 + x for x in p2]
        for p0 in perms3
        for p1 in perms3
        for p2 in perms3
    ]
    g_map = []
    for g in group:
        mp = [None] * 280
        for i, p in enumerate(all_parts):
            trips = []
            sgn = 1
            for a, b, c in p:
                s, t = canon_triple(g[a], g[b], g[c])
                trips.append(t)
                sgn *= s
            trips.sort()
            mp[i] = (part_to_idx[tuple(trips)], sgn)
        g_map.append(mp)

    seen = set()
    orbits = []
    for r in rainbow_idxs:
        for m in range(280):
            if (r, m) in seen:
                continue
            coeff = {}
            orb_keys = set()
            for mp in g_map:
                nr, sr = mp[r]
                nm, sm = mp[m]
                orb_keys.add((nr, nm))
                u, v = (nr, nm) if nr <= nm else (nm, nr)
                coeff[(u, v)] = coeff.get((u, v), 0) + sr * sm
            seen.update(orb_keys)
            nz = [(uv, c) for uv, c in coeff.items() if c != 0]
            if nz:
                orbits.append(nz)

    tdet_poly = {t: det3_poly_chart(*t) for t in itertools.combinations(range(9), 3)}
    ppoly = [
        mul_poly(mul_poly(tdet_poly[p[0]], tdet_poly[p[1]], P), tdet_poly[p[2]], P)
        for p in all_parts
    ]

    gen_rows = []
    for nz in orbits:
        acc = {}
        for (u, v), c in nz:
            for mon, val in mul_poly(ppoly[u], ppoly[v], P):
                nv = (acc.get(mon, 0) + c * val) % P
                if nv:
                    acc[mon] = nv
                else:
                    acc.pop(mon, None)
        gen_rows.append(acc)

    t1 = mul_poly(det3_poly_chart(3, 4, 5), det3_poly_chart(6, 7, 8), P)
    t2 = dict(mul_poly(t1, t1, P))

    rk_wo = sparse_rank_mod(gen_rows, P)
    rk_w = sparse_rank_mod(gen_rows + [t2], P)
    print(
        f"[DEG-2 EXACT CHART B_0=I mod {P}] generators={len(gen_rows)}, "
        f"rank_without={rk_wo}, rank_with={rk_w}, T_deg2_in_span={rk_w == rk_wo} ({time.time() - t0:.2f}s)"
    )
    assert len(gen_rows) == 49 and rk_wo == 9 and rk_w == 10


def check_deg3_exact():
    t0 = time.time()
    sigmas = []
    for p0 in perms3:
        s0 = sgn3(p0)
        for p1 in perms3:
            s1 = sgn3(p1)
            for p2 in perms3:
                s2 = sgn3(p2)
                sigmas.append((
                    s0 * s1 * s2,
                    p0,
                    p1,
                    p2,
                    (p0[0], p0[1], p0[2], 3 + p1[0], 3 + p1[1], 3 + p1[2], 6 + p2[0], 6 + p2[1], 6 + p2[2]),
                ))

    triples = [(a, 3 + b, 6 + c) for a in range(3) for b in range(3) for c in range(3)]
    all_M = []

    def gen_M(idx, cnt, cur):
        if len(cur) == 6:
            if all(c == 2 for c in cnt):
                all_M.append(tuple(cur))
            return
        if idx == 27:
            return
        rem = 6 - len(cur)
        a, b, c = triples[idx]
        for k in range(3):
            if k > rem:
                break
            if cnt[a] + k <= 2 and cnt[b] + k <= 2 and cnt[c] + k <= 2:
                cnt[a] += k
                cnt[b] += k
                cnt[c] += k
                for _ in range(k):
                    cur.append(triples[idx])
                gen_M(idx + 1, cnt, cur)
                for _ in range(k):
                    cur.pop()
                cnt[a] -= k
                cnt[b] -= k
                cnt[c] -= k

    gen_M(0, [0] * 9, [])

    def act_diag(M, g):
        return tuple(sorted((g[a], 3 + g[b - 3], 6 + g[c - 6]) for (a, b, c) in M))

    seen = set()
    diag_reps = []
    for M in all_M:
        if M in seen:
            continue
        orb = {}
        vanishes = False
        for g in perms3:
            Mg = act_diag(M, g)
            sg = sgn3(g)
            if Mg in orb and orb[Mg] != sg:
                vanishes = True
            orb[Mg] = sg
        seen.update(orb.keys())
        if not vanishes:
            diag_reps.append(M)

    prim_info = []
    for M in diag_reps:
        d = {}
        for chi, _, _, _, mp in sigmas:
            s_tot = chi
            tr = []
            for a, b, c in ((0, 3, 6), (1, 4, 7), (2, 5, 8)):
                st, ct = canon_triple(mp[a], mp[b], mp[c])
                s_tot *= st
                tr.append(ct)
            for a, b, c in M:
                st, ct = canon_triple(mp[a], mp[b], mp[c])
                s_tot *= st
                tr.append(ct)
            key = tuple(sorted(tr))
            d[key] = d.get(key, 0) + s_tot
        d = {k: v for k, v in d.items() if v != 0}
        if not d:
            continue
        g = 0
        for v in d.values():
            g = math.gcd(g, abs(v))
        prim_info.append((M, g, {k: v // g for k, v in d.items()}))

    print(
        f"[DEG-3 GENERATORS] total_M={len(all_M)}, diag_reps={len(diag_reps)}, "
        f"nonzero_primitive={len(prim_info)}"
    )
    assert len(all_M) == 1152 and len(prim_info) == 174

    # Precompute rainbow 2x2 minor polynomials on B_0 = I_3
    rpoly = {
        (a, 3 + b, 6 + c): det3_poly_chart(a, 3 + b, 6 + c)
        for a in range(3)
        for b in range(3)
        for c in range(3)
    }

    def expand_mon9(trips):
        poly = {0: 1}
        for t in trips:
            (m1, s1), (m2, s2) = rpoly[t]
            npoly = {}
            for m, c in poly.items():
                k1 = m + m1
                v1 = npoly.get(k1, 0) + c * s1
                if v1:
                    npoly[k1] = v1
                else:
                    npoly.pop(k1, None)
                k2 = m + m2
                v2 = npoly.get(k2, 0) + c * s2
                if v2:
                    npoly[k2] = v2
                else:
                    npoly.pop(k2, None)
            poly = npoly
        return poly

    # Precompute 6-bit per-column monomial action under S_3^3 on chart B_0 = I_3:
    # By GL_3 weight-9 equivariance, (pi . F)(I_3, B_1, B_2) = sgn(p0) * F(I_3, P_{p0}^{-1} B_1 P_{p1}, P_{p0}^{-1} B_2 P_{p2}),
    # so chi(pi) * (pi . F)(I_3, B_1, B_2) = sgn(p1) * sgn(p2) * F(I_3, P_{p0}^{-1} B_1 P_{p1}, P_{p0}^{-1} B_2 P_{p2}).
    col_map = {}
    for p0 in perms3:
        for nc in range(3):
            tbl = [0] * 64
            for val in range(64):
                out = 0
                for r in range(3):
                    e = (val >> (2 * r)) & 3
                    if e:
                        out += e << (2 * (3 * nc + p0[r]))
                tbl[val] = out
            col_map[(p0, nc)] = tbl

    group_tables = []
    for _, p0, p1, p2, _ in sigmas:
        s12 = sgn3(p1) * sgn3(p2)
        group_tables.append((
            s12,
            col_map[(p0, p1[0])],
            col_map[(p0, p1[1])],
            col_map[(p0, p1[2])],
            [x << 18 for x in col_map[(p0, p2[0])]],
            [x << 18 for x in col_map[(p0, p2[1])]],
            [x << 18 for x in col_map[(p0, p2[2])]],
        ))

    D0 = ((0, 3, 6), (1, 4, 7), (2, 5, 8))
    gen_polys_z = []
    for idx, (M, g, prim_plucker) in enumerate(prim_info):
        q = expand_mon9(D0 + M)
        items = [
            (m & 63, (m >> 6) & 63, (m >> 12) & 63, (m >> 18) & 63, (m >> 24) & 63, (m >> 30) & 63, c)
            for m, c in q.items()
        ]
        acc = {}
        for s12, tb0, tb1, tb2, tc0, tc1, tc2 in group_tables:
            for b0, b1, b2, c0, c1, c2, c in items:
                nm = tb0[b0] + tb1[b1] + tb2[b2] + tc0[c0] + tc1[c1] + tc2[c2]
                acc[nm] = acc.get(nm, 0) + s12 * c
        out = {}
        for k, v in acc.items():
            if v:
                assert v % g == 0, f"Chart coefficient not divisible by g={g}!"
                out[k] = v // g
        # Cross-check equivariant expansion against direct term-by-term Plucker expansion on generator 0
        if idx == 0:
            direct0 = {}
            for mon, cv in prim_plucker.items():
                for k, v in expand_mon9(mon).items():
                    nv = direct0.get(k, 0) + cv * v
                    if nv:
                        direct0[k] = nv
                    else:
                        direct0.pop(k, None)
            assert out == direct0, "Equivariant chart expansion mismatch!"
        gen_polys_z.append(out)

    d1 = det3_poly_chart(3, 4, 5)
    d2 = det3_poly_chart(6, 7, 8)
    d1_3 = mul_poly(mul_poly(d1, d1), d1)
    d2_3 = mul_poly(mul_poly(d2, d2), d2)
    T_z = dict(mul_poly(d1_3, d2_3))

    rk2_wo = sparse_rank_mod(gen_polys_z, 2)
    rk2_w = sparse_rank_mod(gen_polys_z + [T_z], 2)
    print(
        f"[DEG-3 EXACT CHART B_0=I mod 2] rank_without={rk2_wo}, rank_with={rk2_w}, "
        f"T_in_F2_span={rk2_w == rk2_wo}"
    )
    assert rk2_wo == 29 and rk2_w == 30

    rk3_wo = sparse_rank_mod(gen_polys_z, 3)
    rk3_w = sparse_rank_mod(gen_polys_z + [T_z], 3)
    print(
        f"[DEG-3 EXACT CHART B_0=I mod 3] rank_without={rk3_wo}, rank_with={rk3_w}, "
        f"T_in_F3_span={rk3_w == rk3_wo} ({time.time() - t0:.2f}s)"
    )
    assert rk3_wo == 40 and rk3_w == 40


if __name__ == "__main__":
    check_deg2_exact()
    check_deg3_exact()
    print("ALL EXACT POLYNOMIAL-COEFFICIENT SHARPNESS CHECKS PASSED.")
