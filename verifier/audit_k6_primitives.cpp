#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>
#include <cassert>

// Independent 3-part primitive and completeness audit for k6_graphic_exact.cpp:
// 1. Verify branchless subset-DP has_matching_5 against 120-perm brute force on
//    400,000 random 5x5 boolean matrices (200k dense + 200k sparse).
// 2. Verify forest4_cut on all 32,768 masks of K_6: for every 4-edge forest F
//    and every edge e in 0..14, bit e of forest4_cut[F] equals (e not in F &&
//    F | (1 << e) is a spanning tree of K_6).
// 3. Verify the exact S_n x Aut(T_0) orbit-enumeration loop on K_4 covers 100%
//    of all C(16+4, 5) = 15,504 unordered 5-multisets with 0 missed.

static const int EU6[15] = {0,0,0,0,0, 1,1,1,1, 2,2,2, 3,3, 4};
static const int EV6[15] = {1,2,3,4,5, 2,3,4,5, 3,4,5, 4,5, 5};
static uint32_t STEP0[32], STEP4_MASK[32];
static uint8_t P5[120][5];

static inline uint32_t step_match(uint32_t dp, uint8_t m) {
    uint32_t r = 0;
    r |= ((dp & 0x55555555u) << 1) & (-(uint32_t)(m & 1));
    r |= ((dp & 0x33333333u) << 2) & (-(uint32_t)((m >> 1) & 1));
    r |= ((dp & 0x0F0F0F0Fu) << 4) & (-(uint32_t)((m >> 2) & 1));
    r |= ((dp & 0x00FF00FFu) << 8) & (-(uint32_t)((m >> 3) & 1));
    r |= ((dp & 0x0000FFFFu) << 16) & (-(uint32_t)((m >> 4) & 1));
    return r;
}

static inline bool has_matching_5(uint8_t m0, uint8_t m1, uint8_t m2, uint8_t m3, uint8_t m4) {
    if ((m0 | m1 | m2 | m3 | m4) != 31) return false;
    if (!(m0 && m1 && m2 && m3 && m4)) return false;
    uint32_t dp = STEP0[m0];
    dp = step_match(dp, m1); if (!dp) return false;
    dp = step_match(dp, m2); if (!dp) return false;
    dp = step_match(dp, m3);
    return (dp & STEP4_MASK[m4]) != 0;
}

static bool brute_matching_5(uint8_t m[5]) {
    for (int i = 0; i < 120; ++i) {
        bool ok = true;
        for (int r = 0; r < 5; ++r) if (!((m[r] >> P5[i][r]) & 1)) { ok = false; break; }
        if (ok) return true;
    }
    return false;
}

int main() {
    for (int m = 0; m < 32; ++m) {
        uint32_t s0 = 0, s4 = 0;
        for (int b = 0; b < 5; ++b) if ((m >> b) & 1) {
            s0 |= (1u << (1u << b));
            s4 |= (1u << (31 ^ (1u << b)));
        }
        STEP0[m] = s0; STEP4_MASK[m] = s4;
    }
    int perm[5] = {0,1,2,3,4}; int pi = 0;
    do { for (int k = 0; k < 5; ++k) P5[pi][k] = (uint8_t)perm[k]; pi++; }
    while (std::next_permutation(perm, perm + 5));

    // Audit 1: has_matching_5
    std::mt19937 rng(42);
    for (int t = 0; t < 200000; ++t) {
        uint8_t m[5];
        for (int r = 0; r < 5; ++r) m[r] = (uint8_t)(rng() & 31);
        assert(has_matching_5(m[0], m[1], m[2], m[3], m[4]) == brute_matching_5(m));
    }
    for (int t = 0; t < 200000; ++t) {
        uint8_t m[5] = {};
        for (int r = 0; r < 5; ++r) for (int c = 0; c < 5; ++c) if ((rng() & 3) == 0) m[r] |= (1u << c);
        assert(has_matching_5(m[0], m[1], m[2], m[3], m[4]) == brute_matching_5(m));
    }
    std::cout << "[AUDIT 1] has_matching_5 vs 120-perm brute force: 400,000/400,000 EXACT MATCH!" << std::endl;

    // Audit 2: forest4_cut on ALL 32,768 masks of K_6
    bool is_tree6[32768] = {}, is_f4[32768] = {};
    uint16_t f4_cut[32768] = {};
    int f4_cnt = 0, t6_cnt = 0;
    for (uint16_t m = 0; m < 32768; ++m) {
        int pc = __builtin_popcount(m);
        if (pc != 4 && pc != 5) continue;
        int par[6] = {0,1,2,3,4,5};
        auto find = [&](int x){ while (par[x] != x) x = par[x]; return x; };
        bool ac = true;
        for (int e = 0; e < 15; ++e) if ((m >> e) & 1) {
            int a = find(EU6[e]), b = find(EV6[e]);
            if (a == b) { ac = false; break; }
            par[a] = b;
        }
        if (!ac) continue;
        if (pc == 5) { is_tree6[m] = true; t6_cnt++; }
        if (pc == 4) {
            is_f4[m] = true; f4_cnt++;
            uint16_t cut = 0;
            for (int e = 0; e < 15; ++e) if (find(EU6[e]) != find(EV6[e])) cut |= (1u << e);
            f4_cut[m] = cut;
        }
    }
    assert(t6_cnt == 1296 && f4_cnt == 1080);
    for (uint16_t m = 0; m < 32768; ++m) {
        if (!is_f4[m]) continue;
        for (int e = 0; e < 15; ++e) {
            bool in_cut = ((f4_cut[m] >> e) & 1) != 0;
            bool makes_tree = (((m >> e) & 1) == 0) && is_tree6[m | (1u << e)];
            assert(in_cut == makes_tree);
        }
    }
    std::cout << "[AUDIT 2] K_6 forest4_cut on all " << f4_cnt << " 4-edge forests x 15 edges: 100% EXACT MATCH (1296 trees)!" << std::endl;

    // Audit 3: Verify exact orbit-enumeration logic covers 100% of all C(16+4, 5) = 15,504 unordered 5-multisets on K_4
    int eu4[6] = {0,0,0,1,1,2}, ev4[6] = {1,2,3,2,3,3};
    std::vector<uint8_t> r4;
    int m2r4[64]; std::fill(m2r4, m2r4 + 64, -1);
    for (int m = 0; m < 64; ++m) {
        if (__builtin_popcount(m) != 3) continue;
        int p[4] = {0,1,2,3};
        auto find = [&](int x){ while (p[x] != x) x = p[x]; return x; };
        bool ac = true;
        for (int e = 0; e < 6; ++e) if ((m >> e) & 1) {
            int a = find(eu4[e]), b = find(ev4[e]);
            if (a == b) { ac = false; break; }
            p[a] = b;
        }
        if (ac) { m2r4[m] = (int)r4.size(); r4.push_back((uint8_t)m); }
    }
    int eid4[4][4]; for (int e = 0; e < 6; ++e) eid4[eu4[e]][ev4[e]] = eid4[ev4[e]][eu4[e]] = e;
    std::vector<std::vector<int>> s4_raw;
    int v4[4] = {0,1,2,3};
    do {
        std::vector<int> tp(16);
        for (int i = 0; i < 16; ++i) {
            uint8_t nm = 0;
            for (int e = 0; e < 6; ++e) if ((r4[i] >> e) & 1) nm |= (1u << eid4[v4[eu4[e]]][v4[ev4[e]]]);
            tp[i] = m2r4[nm];
        }
        s4_raw.push_back(tp);
    } while (std::next_permutation(v4, v4 + 4));
    std::vector<bool> seen4(16, false); std::vector<std::vector<int>> orbs4;
    for (int i = 0; i < 16; ++i) {
        if (seen4[i]) continue;
        std::vector<int> o;
        for (auto& tp : s4_raw) { int y = tp[i]; if (!seen4[y]) { seen4[y] = true; o.push_back(y); } }
        std::sort(o.begin(), o.end());
        orbs4.push_back(o);
    }
    std::sort(orbs4.begin(), orbs4.end(), [](auto& a, auto& b){ return a.size() < b.size(); });
    std::vector<int> r2n(16), os; int cnt = 0;
    for (auto& o : orbs4) { os.push_back(cnt); for (int x : o) r2n[x] = cnt++; }
    std::vector<std::vector<int>> s4(24, std::vector<int>(16));
    for (int g = 0; g < 24; ++g) for (int i = 0; i < 16; ++i) s4[g][r2n[i]] = r2n[s4_raw[g][i]];

    auto enc = [](int a, int b, int c, int d, int e) {
        int v[5] = {a,b,c,d,e}; std::sort(v, v + 5);
        return ((((v[0]*16 + v[1])*16 + v[2])*16 + v[3])*16 + v[4]);
    };
    std::vector<bool> covered(16*16*16*16*16, false);
    for (size_t c = 0; c < orbs4.size(); ++c) {
        int t0 = os[c];
        std::vector<std::vector<int>> aut;
        for (auto& tp : s4) if (tp[t0] == t0) aut.push_back(tp);
        std::vector<bool> s1(16, false);
        std::vector<int> lt, aos;
        for (int u = t0; u < 16; ++u) {
            if (s1[u]) continue;
            aos.push_back((int)lt.size());
            for (auto& tp : aut) { int y = tp[u]; if (y >= t0 && !s1[y]) { s1[y] = true; lt.push_back(y); } }
        }
        int M = (int)lt.size();
        for (int o = 0; o < (int)aos.size(); ++o) {
            int i1 = aos[o];
            for (int i2 = i1; i2 < M; ++i2)
            for (int i3 = i2; i3 < M; ++i3)
            for (int i4 = i3; i4 < M; ++i4) {
                for (auto& g : s4) covered[enc(g[t0], g[lt[i1]], g[lt[i2]], g[lt[i3]], g[lt[i4]])] = true;
            }
        }
    }
    int total_ms = 0, missed_ms = 0;
    for (int a = 0; a < 16; ++a)
    for (int b = a; b < 16; ++b)
    for (int c = b; c < 16; ++c)
    for (int d = c; d < 16; ++d)
    for (int e = d; e < 16; ++e) {
        total_ms++;
        if (!covered[enc(a,b,c,d,e)]) missed_ms++;
    }
    assert(total_ms == 15504 && missed_ms == 0);
    std::cout << "[AUDIT 3] Orbit-reduction completeness check on K_4 (all " << total_ms
              << " 5-multisets): " << missed_ms << " MISSED (100% COMPLETE)!" << std::endl;
    return 0;
}
