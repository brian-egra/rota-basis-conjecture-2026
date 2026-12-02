#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <atomic>
#include <chrono>
#ifdef _OPENMP
#include <omp.h>
#endif

// ============================================================================
// Exhaustive exact verification for K_5 graphic matroids:
// 1. Litmus: all S_5-reduced 4-multisets of spanning trees of K_5 (rank 4).
// 2. Exact (m = 5, r = 4) circulant: all S_5-reduced 5-multisets of spanning
//    trees of K_5 (proving both disconnected rank-5 graphic partition 4 + 1
//    and the deg_G(v) = 5 leaf-reduction of K_6).
//
// At m = 5, r = 4, each column omits a distinct single row, so the circulant
// hypergraph is fully S_5-symmetric in row order.
//
// Build (Linux / GCC with OpenMP):
//   g++ -O3 -std=c++20 -fopenmp k5_circulant_exact.cpp -o k5_circulant_exact
// Usage:
//   ./k5_circulant_exact [num_threads]
// ============================================================================

struct Tree {
    uint16_t mask;
    uint8_t e[4];
};

static const int eu[10] = {0,0,0,0,1,1,1,2,2,3};
static const int ev[10] = {1,2,3,4,2,3,4,3,4,4};
static bool is_tree_mask[1024];
static bool is_forest3[1024];
static uint8_t P4[24][4];

static bool check_tree(uint16_t mask) {
    if (__builtin_popcount(mask) != 4) return false;
    int p[5] = {0,1,2,3,4};
    auto find = [&](int x) { while (p[x] != x) x = p[x]; return x; };
    for (int e = 0; e < 10; ++e) {
        if ((mask >> e) & 1) {
            int a = find(eu[e]), b = find(ev[e]);
            if (a == b) return false;
            p[a] = b;
        }
    }
    return true;
}

static bool solve_k5_4(const Tree& t0, const Tree& t1, const Tree& t2, const Tree& t3) {
    uint16_t b0[4];
    for (int c = 0; c < 4; ++c) b0[c] = (uint16_t)(1u << t0.e[c]);
    for (int i1 = 0; i1 < 24; ++i1) {
        uint16_t b1[4];
        bool ok1 = true;
        for (int c = 0; c < 4; ++c) {
            uint16_t bit = (uint16_t)(1u << t1.e[P4[i1][c]]);
            if (b0[c] & bit) { ok1 = false; break; }
            b1[c] = b0[c] | bit;
        }
        if (!ok1) continue;
        for (int i2 = 0; i2 < 24; ++i2) {
            uint16_t b2[4];
            bool ok2 = true;
            for (int c = 0; c < 4; ++c) {
                uint16_t bit = (uint16_t)(1u << t2.e[P4[i2][c]]);
                if (b1[c] & bit) { ok2 = false; break; }
                uint16_t m = b1[c] | bit;
                if (!is_forest3[m]) { ok2 = false; break; }
                b2[c] = m;
            }
            if (!ok2) continue;
            for (int i3 = 0; i3 < 24; ++i3) {
                bool ok3 = true;
                for (int c = 0; c < 4; ++c) {
                    uint16_t bit = (uint16_t)(1u << t3.e[P4[i3][c]]);
                    if ((b2[c] & bit) || !is_tree_mask[b2[c] | bit]) { ok3 = false; break; }
                }
                if (ok3) return true;
            }
        }
    }
    return false;
}

// Column c in {0..4} receives one edge from each row r != c.
static bool solve_k5_circ5(const Tree* T[5]) {
    const Tree& t0 = *T[0];
    const Tree& t1 = *T[1];
    const Tree& t2 = *T[2];
    const Tree& t3 = *T[3];
    const Tree& t4 = *T[4];

    for (int i0 = 0; i0 < 24; ++i0) {
        uint16_t c1_0 = (uint16_t)(1u << t0.e[P4[i0][0]]);
        uint16_t c2_0 = (uint16_t)(1u << t0.e[P4[i0][1]]);
        uint16_t c3_0 = (uint16_t)(1u << t0.e[P4[i0][2]]);
        uint16_t c4_0 = (uint16_t)(1u << t0.e[P4[i0][3]]);
        for (int i1 = 0; i1 < 24; ++i1) {
            uint16_t c0_1 = (uint16_t)(1u << t1.e[P4[i1][0]]);
            uint16_t b2 = (uint16_t)(1u << t1.e[P4[i1][1]]); if (c2_0 & b2) continue;
            uint16_t b3 = (uint16_t)(1u << t1.e[P4[i1][2]]); if (c3_0 & b3) continue;
            uint16_t b4 = (uint16_t)(1u << t1.e[P4[i1][3]]); if (c4_0 & b4) continue;
            uint16_t c2_1 = c2_0 | b2;
            uint16_t c3_1 = c3_0 | b3;
            uint16_t c4_1 = c4_0 | b4;
            for (int i2 = 0; i2 < 24; ++i2) {
                uint16_t a0 = (uint16_t)(1u << t2.e[P4[i2][0]]); if (c0_1 & a0) continue;
                uint16_t a1 = (uint16_t)(1u << t2.e[P4[i2][1]]); if (c1_0 & a1) continue;
                uint16_t a3 = (uint16_t)(1u << t2.e[P4[i2][2]]); if (c3_1 & a3) continue;
                uint16_t c3_2 = c3_1 | a3; if (!is_forest3[c3_2]) continue;
                uint16_t a4 = (uint16_t)(1u << t2.e[P4[i2][3]]); if (c4_1 & a4) continue;
                uint16_t c4_2 = c4_1 | a4; if (!is_forest3[c4_2]) continue;
                uint16_t c0_2 = c0_1 | a0;
                uint16_t c1_2 = c1_0 | a1;
                for (int i3 = 0; i3 < 24; ++i3) {
                    uint16_t d4 = (uint16_t)(1u << t3.e[P4[i3][3]]);
                    if ((c4_2 & d4) || !is_tree_mask[c4_2 | d4]) continue;
                    uint16_t d0 = (uint16_t)(1u << t3.e[P4[i3][0]]); if (c0_2 & d0) continue;
                    uint16_t c0_3 = c0_2 | d0; if (!is_forest3[c0_3]) continue;
                    uint16_t d1 = (uint16_t)(1u << t3.e[P4[i3][1]]); if (c1_2 & d1) continue;
                    uint16_t c1_3 = c1_2 | d1; if (!is_forest3[c1_3]) continue;
                    uint16_t d2 = (uint16_t)(1u << t3.e[P4[i3][2]]); if (c2_1 & d2) continue;
                    uint16_t c2_3 = c2_1 | d2; if (!is_forest3[c2_3]) continue;
                    for (int i4 = 0; i4 < 24; ++i4) {
                        uint16_t f0 = (uint16_t)(1u << t4.e[P4[i4][0]]);
                        if ((c0_3 & f0) || !is_tree_mask[c0_3 | f0]) continue;
                        uint16_t f1 = (uint16_t)(1u << t4.e[P4[i4][1]]);
                        if ((c1_3 & f1) || !is_tree_mask[c1_3 | f1]) continue;
                        uint16_t f2 = (uint16_t)(1u << t4.e[P4[i4][2]]);
                        if ((c2_3 & f2) || !is_tree_mask[c2_3 | f2]) continue;
                        uint16_t f3 = (uint16_t)(1u << t4.e[P4[i4][3]]);
                        if ((c3_2 & f3) || !is_tree_mask[c3_2 | f3]) continue;
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    int n_threads = (argc > 1) ? std::atoi(argv[1]) : 36;
#ifdef _OPENMP
    omp_set_num_threads(n_threads);
#else
    (void)n_threads;
#endif

    uint8_t p[4] = {0,1,2,3};
    int pi = 0;
    do {
        for (int k = 0; k < 4; ++k) P4[pi][k] = p[k];
        pi++;
    } while (std::next_permutation(p, p + 4));

    std::vector<Tree> trees;
    for (uint16_t m = 0; m < 1024; ++m) {
        is_tree_mask[m] = check_tree(m);
        if (is_tree_mask[m]) {
            Tree t; t.mask = m; int k = 0;
            for (int e = 0; e < 10; ++e) if ((m >> e) & 1) t.e[k++] = (uint8_t)e;
            trees.push_back(t);
        }
        if (__builtin_popcount(m) == 3) {
            int par[5] = {0,1,2,3,4};
            auto find = [&](int x){ while (par[x] != x) x = par[x]; return x; };
            bool ok = true;
            for (int e = 0; e < 10; ++e) if ((m >> e) & 1) {
                int a = find(eu[e]), b = find(ev[e]);
                if (a == b) { ok = false; break; }
                par[a] = b;
            }
            is_forest3[m] = ok;
        } else {
            is_forest3[m] = false;
        }
    }
    int N = (int)trees.size();
    std::cout << "K_5 spanning trees: " << N << std::endl;

    int edge_id[5][5];
    for (int e = 0; e < 10; ++e) edge_id[eu[e]][ev[e]] = edge_id[ev[e]][eu[e]] = e;
    std::vector<std::array<int, 125>> s5_tree_perm;
    int vperm[5] = {0,1,2,3,4};
    std::vector<int> mask_to_id(1024, -1);
    for (int i = 0; i < N; ++i) mask_to_id[trees[i].mask] = i;
    do {
        std::array<int, 125> tp;
        for (int i = 0; i < N; ++i) {
            uint16_t nm = 0;
            for (int k = 0; k < 4; ++k) {
                int e = trees[i].e[k];
                nm |= (uint16_t)(1u << edge_id[vperm[eu[e]]][vperm[ev[e]]]);
            }
            tp[i] = mask_to_id[nm];
        }
        s5_tree_perm.push_back(tp);
    } while (std::next_permutation(vperm, vperm + 5));

    std::vector<bool> seen(N, false);
    std::vector<int> rep_t0;
    for (int i = 0; i < N; ++i) {
        if (seen[i]) continue;
        rep_t0.push_back(i);
        for (const auto& tp : s5_tree_perm) seen[tp[i]] = true;
    }
    std::cout << "Unlabeled trees on K_5: " << rep_t0.size() << std::endl;

    // 1. Litmus: all S_5-reduced 4-multisets of K_5 spanning trees (n = 4 graphic)
    auto t_start = std::chrono::steady_clock::now();
    std::atomic<uint64_t> checked4{0}, failed4{0};
    for (int t0 : rep_t0) {
        std::vector<std::array<int, 125>> aut;
        for (const auto& tp : s5_tree_perm) if (tp[t0] == t0) aut.push_back(tp);
        std::vector<bool> s1(N, false);
        std::vector<int> rep_t1;
        for (int t1 = 0; t1 < N; ++t1) {
            if (s1[t1]) continue;
            rep_t1.push_back(t1);
            for (const auto& tp : aut) s1[tp[t1]] = true;
        }
#ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic)
#endif
        for (size_t idx1 = 0; idx1 < rep_t1.size(); ++idx1) {
            int t1 = rep_t1[idx1];
            uint64_t lc = 0, lf = 0;
            for (int t2 = 0; t2 < N; ++t2) {
                for (int t3 = t2; t3 < N; ++t3) {
                    lc++;
                    if (!solve_k5_4(trees[t0], trees[t1], trees[t2], trees[t3])) lf++;
                }
            }
            checked4 += lc;
            failed4 += lf;
        }
    }
    double dt4 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "[LITMUS K_5 n=4 GRAPHIC] checked=" << checked4.load()
              << " failed=" << failed4.load() << " time=" << dt4 << "s" << std::endl;

    // 2. Exact K_5 (m = 5, r = 4) circulant across 100% of unordered 5-multisets
    auto t5_start = std::chrono::steady_clock::now();
    std::atomic<uint64_t> checked5{0}, failed5{0};
    for (int t0 : rep_t0) {
        std::vector<std::array<int, 125>> aut;
        for (const auto& tp : s5_tree_perm) if (tp[t0] == t0) aut.push_back(tp);
        std::vector<bool> s1(N, false);
        std::vector<int> rep_t1;
        for (int t1 = 0; t1 < N; ++t1) {
            if (s1[t1]) continue;
            rep_t1.push_back(t1);
            for (const auto& tp : aut) s1[tp[t1]] = true;
        }
        std::cout << "  T0=" << t0 << " (|Aut|=" << aut.size() << ", rep_t1=" << rep_t1.size() << ")..." << std::flush;
        std::vector<std::pair<int,int>> tasks;
        for (int t1 : rep_t1) {
            for (int t2 = 0; t2 < N; ++t2) tasks.push_back({t1, t2});
        }
        uint64_t prev_c = checked5.load();
#ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic, 4)
#endif
        for (size_t ti = 0; ti < tasks.size(); ++ti) {
            int t1 = tasks[ti].first;
            int t2 = tasks[ti].second;
            uint64_t lc = 0, lf = 0;
            for (int t3 = t2; t3 < N; ++t3) {
                for (int t4 = t3; t4 < N; ++t4) {
                    lc++;
                    const Tree* arr[5] = {&trees[t0], &trees[t1], &trees[t2], &trees[t3], &trees[t4]};
                    if (!solve_k5_circ5(arr)) {
                        lf++;
#ifdef _OPENMP
                        #pragma omp critical
#endif
                        {
                            if (failed5.load() < 5)
                                std::cout << "\n  COUNTEREXAMPLE: " << t0 << " " << t1 << " " << t2 << " " << t3 << " " << t4 << std::endl;
                        }
                    }
                }
            }
            checked5 += lc;
            failed5 += lf;
        }
        double dt_cur = std::chrono::duration<double>(std::chrono::steady_clock::now() - t5_start).count();
        std::cout << " done (+" << (checked5.load() - prev_c) << ", failed=" << failed5.load() << ", t=" << dt_cur << "s)" << std::endl;
    }
    double dt5 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t5_start).count();
    std::cout << "[EXACT K_5 m=5,r=4 CIRCULANT] checked=" << checked5.load()
              << " failed=" << failed5.load() << " time=" << dt5 << "s" << std::endl;
    return (failed4.load() == 0 && failed5.load() == 0) ? 0 : 1;
}
