#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <chrono>
#include <cassert>

// ============================================================================
// Exhaustive exact verification of the 3-regular circulant (m = 5, r = 3)
// for ALL 16^5 = 1,048,576 ORDERED 5-tuples (T_0, T_1, T_2, T_3, T_4) of
// spanning trees of K_4 with ZERO row relabeling.
//
// Matching the exact Lean definition `circCol` at m = 5, r = 3:
//   Col 0 receives from rows {0, 1, 2}
//   Col 1 receives from rows {1, 2, 3}
//   Col 2 receives from rows {2, 3, 4}
//   Col 3 receives from rows {3, 4, 0}
//   Col 4 receives from rows {4, 0, 1}
// Equivalently:
//   Row 0 -> cols (0, 3, 4)
//   Row 1 -> cols (1, 4, 0)
//   Row 2 -> cols (2, 0, 1)  [col 0 finishes]
//   Row 3 -> cols (3, 1, 2)  [col 1 finishes]
//   Row 4 -> cols (4, 2, 3)  [cols 2, 3, 4 finish]
//
// Combined with Lean-verified `hasCirculantDecomp_directSumRect`,
// `rota_rank1_circulant`, and `rota_rank2_circulant`, this completely resolves
// disconnected rank-5 graphic partitions 3 + 2 and 3 + 1 + 1.
// ============================================================================

static const int EU4[6] = {0,0,0,1,1,2};
static const int EV4[6] = {1,2,3,2,3,3};
static bool is_tree4[64];
static uint8_t P3[6][3];

struct Tree4 {
    uint8_t mask;
    uint8_t e[3];
};

static inline bool solve_k4_circ5(const Tree4& t0, const Tree4& t1, const Tree4& t2,
                                  const Tree4& t3, const Tree4& t4) {
    for (int i0 = 0; i0 < 6; ++i0) {
        uint8_t c0_0 = (uint8_t)(1u << t0.e[P3[i0][0]]);
        uint8_t c3_0 = (uint8_t)(1u << t0.e[P3[i0][1]]);
        uint8_t c4_0 = (uint8_t)(1u << t0.e[P3[i0][2]]);
        for (int i1 = 0; i1 < 6; ++i1) {
            uint8_t b0 = (uint8_t)(1u << t1.e[P3[i1][2]]); if (c0_0 & b0) continue;
            uint8_t b4 = (uint8_t)(1u << t1.e[P3[i1][1]]); if (c4_0 & b4) continue;
            uint8_t c1_1 = (uint8_t)(1u << t1.e[P3[i1][0]]);
            uint8_t c0_1 = c0_0 | b0;
            uint8_t c4_1 = c4_0 | b4;
            for (int i2 = 0; i2 < 6; ++i2) {
                uint8_t d0 = (uint8_t)(1u << t2.e[P3[i2][1]]);
                if ((c0_1 & d0) || !is_tree4[c0_1 | d0]) continue; // col 0 finishes
                uint8_t d1 = (uint8_t)(1u << t2.e[P3[i2][2]]); if (c1_1 & d1) continue;
                uint8_t c2_2 = (uint8_t)(1u << t2.e[P3[i2][0]]);
                uint8_t c1_2 = c1_1 | d1;
                for (int i3 = 0; i3 < 6; ++i3) {
                    uint8_t f1 = (uint8_t)(1u << t3.e[P3[i3][1]]);
                    if ((c1_2 & f1) || !is_tree4[c1_2 | f1]) continue; // col 1 finishes
                    uint8_t f2 = (uint8_t)(1u << t3.e[P3[i3][2]]); if (c2_2 & f2) continue;
                    uint8_t f3 = (uint8_t)(1u << t3.e[P3[i3][0]]); if (c3_0 & f3) continue;
                    uint8_t c2_3 = c2_2 | f2;
                    uint8_t c3_3 = c3_0 | f3;
                    for (int i4 = 0; i4 < 6; ++i4) {
                        uint8_t g2 = (uint8_t)(1u << t4.e[P3[i4][1]]);
                        if ((c2_3 & g2) || !is_tree4[c2_3 | g2]) continue; // col 2 finishes
                        uint8_t g3 = (uint8_t)(1u << t4.e[P3[i4][2]]);
                        if ((c3_3 & g3) || !is_tree4[c3_3 | g3]) continue; // col 3 finishes
                        uint8_t g4 = (uint8_t)(1u << t4.e[P3[i4][0]]);
                        if ((c4_1 & g4) || !is_tree4[c4_1 | g4]) continue; // col 4 finishes
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

int main() {
    uint8_t p[3] = {0,1,2};
    int pi = 0;
    do {
        for (int k = 0; k < 3; ++k) P3[pi][k] = p[k];
        pi++;
    } while (std::next_permutation(p, p + 3));

    std::vector<Tree4> trees;
    for (uint8_t m = 0; m < 64; ++m) {
        is_tree4[m] = false;
        if (__builtin_popcount(m) != 3) continue;
        int par[4] = {0,1,2,3};
        auto find = [&](int x){ while (par[x] != x) x = par[x]; return x; };
        bool ac = true;
        for (int e = 0; e < 6; ++e) if ((m >> e) & 1) {
            int a = find(EU4[e]), b = find(EV4[e]);
            if (a == b) { ac = false; break; }
            par[a] = b;
        }
        if (ac) {
            is_tree4[m] = true;
            Tree4 t; t.mask = m; int k = 0;
            for (int e = 0; e < 6; ++e) if ((m >> e) & 1) t.e[k++] = (uint8_t)e;
            trees.push_back(t);
        }
    }
    assert(trees.size() == 16);

    auto t0 = std::chrono::steady_clock::now();
    uint64_t checked = 0, failed = 0;
    for (int a = 0; a < 16; ++a)
    for (int b = 0; b < 16; ++b)
    for (int c = 0; c < 16; ++c)
    for (int d = 0; d < 16; ++d)
    for (int e = 0; e < 16; ++e) {
        checked++;
        if (!solve_k4_circ5(trees[a], trees[b], trees[c], trees[d], trees[e])) {
            failed++;
        }
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[EXACT K_4 m=5,r=3 ORDERED CIRCULANT (ZERO RELABELING)] checked=" << checked
              << " failed=" << failed << " time=" << dt << "s" << std::endl;
    assert(checked == 1048576 && failed == 0);
    return 0;
}
