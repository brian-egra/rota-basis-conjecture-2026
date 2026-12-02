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
// Exhaustive exact verification of Rota's Basis Conjecture for all connected
// rank-5 graphic matroids (all 5-multisets of spanning trees of K_6, covering
// arbitrary multigraphs on 6 vertices with arbitrary parallel edges).
//
// Build (Linux / GCC with OpenMP):
//   g++ -O3 -std=c++20 -fopenmp k6_graphic_exact.cpp -o k6_graphic_exact
// Usage:
//   ./k6_graphic_exact [min_orbit] [max_orbit] [num_threads]
//   Example (all 6 orbits on 32 threads): ./k6_graphic_exact 0 5 32
// ============================================================================

static const int EU6[15] = {0,0,0,0,0, 1,1,1,1, 2,2,2, 3,3, 4};
static const int EV6[15] = {1,2,3,4,5, 2,3,4,5, 3,4,5, 4,5, 5};

struct Tree6 {
    uint16_t mask;
    uint8_t e[5];
    uint8_t deg[6];
};

static bool is_tree6[32768];
static bool is_forest3_6[32768];
static bool is_forest4_6[32768];
static uint16_t forest4_cut[32768];
static uint8_t P5[120][5];
static uint32_t STEP0[32];
static uint32_t STEP4_MASK[32];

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
    dp = step_match(dp, m1);
    if (!dp) return false;
    dp = step_match(dp, m2);
    if (!dp) return false;
    dp = step_match(dp, m3);
    return (dp & STEP4_MASK[m4]) != 0;
}

static constexpr int MAX_B2 = 16;
struct B2Cache {
    int count;
    uint16_t b2[MAX_B2][5];
};

static void build_b2_cache(const Tree6& t0, const Tree6& t1, const Tree6& t2, B2Cache& bc) {
    bc.count = 0;
    uint16_t b0[5];
    for (int c = 0; c < 5; ++c) b0[c] = (uint16_t)(1u << t0.e[c]);
    for (int s1 = 0; s1 < 120 && bc.count < MAX_B2; ++s1) {
        int i1 = (s1 * 7) % 120;
        uint16_t b1[5]; bool ok1 = true;
        for (int c = 0; c < 5; ++c) {
            uint16_t bit = (uint16_t)(1u << t1.e[P5[i1][c]]);
            if (b0[c] & bit) { ok1 = false; break; }
            b1[c] = b0[c] | bit;
        }
        if (!ok1) continue;
        for (int s2 = 0; s2 < 120 && bc.count < MAX_B2; ++s2) {
            int i2 = (s2 * 13 + s1 * 5) % 120;
            uint16_t b2[5]; bool ok2 = true;
            for (int c = 0; c < 5; ++c) {
                uint16_t bit = (uint16_t)(1u << t2.e[P5[i2][c]]);
                if (b1[c] & bit) { ok2 = false; break; }
                uint16_t m = b1[c] | bit;
                if (!is_forest3_6[m]) { ok2 = false; break; }
                b2[c] = m;
            }
            if (!ok2) continue;
            for (int c = 0; c < 5; ++c) bc.b2[bc.count][c] = b2[c];
            bc.count++;
            break;
        }
    }
}

static constexpr int MAX_CACHED = 16;
struct CutCache {
    int count;
    int next_bi;
    uint8_t ecm[MAX_CACHED][15];
};

static inline void expand_cut_cache(const B2Cache& bc, const Tree6& t3, CutCache& cc, int target) {
    while (cc.next_bi < bc.count && cc.count < target) {
        int bi = cc.next_bi++;
        const uint16_t* b2 = bc.b2[bi];
        for (int s3 = 0; s3 < 120; ++s3) {
            int i3 = (s3 * 11 + bi * 17) % 120;
            uint16_t cuts[5]; bool ok3 = true;
            for (int c = 0; c < 5; ++c) {
                uint16_t bit = (uint16_t)(1u << t3.e[P5[i3][c]]);
                if (b2[c] & bit) { ok3 = false; break; }
                uint16_t m = b2[c] | bit;
                if (!is_forest4_6[m]) { ok3 = false; break; }
                cuts[c] = forest4_cut[m];
            }
            if (!ok3) continue;
            uint8_t* ecm = cc.ecm[cc.count];
            for (int e = 0; e < 15; ++e) {
                uint8_t mask = 0;
                for (int c = 0; c < 5; ++c) mask |= (uint8_t)(((cuts[c] >> e) & 1u) << c);
                ecm[e] = mask;
            }
            cc.count++;
            break;
        }
    }
}

static bool solve_k6_full(const Tree6& t0, const Tree6& t1, const Tree6& t2, const Tree6& t3, const Tree6& t4) {
    uint16_t b0[5];
    for (int c = 0; c < 5; ++c) b0[c] = (uint16_t)(1u << t0.e[c]);
    for (int s1 = 0; s1 < 120; ++s1) {
        int i1 = (s1 * 19) % 120;
        uint16_t b1[5]; bool ok1 = true;
        for (int c = 0; c < 5; ++c) {
            uint16_t bit = (uint16_t)(1u << t1.e[P5[i1][c]]);
            if (b0[c] & bit) { ok1 = false; break; }
            b1[c] = b0[c] | bit;
        }
        if (!ok1) continue;
        for (int s2 = 0; s2 < 120; ++s2) {
            int i2 = (s2 * 23) % 120;
            uint16_t b2[5]; bool ok2 = true;
            for (int c = 0; c < 5; ++c) {
                uint16_t bit = (uint16_t)(1u << t2.e[P5[i2][c]]);
                if (b1[c] & bit) { ok2 = false; break; }
                uint16_t m = b1[c] | bit;
                if (!is_forest3_6[m]) { ok2 = false; break; }
                b2[c] = m;
            }
            if (!ok2) continue;
            for (int s3 = 0; s3 < 120; ++s3) {
                int i3 = (s3 * 29) % 120;
                uint16_t cuts[5]; bool ok3 = true;
                for (int c = 0; c < 5; ++c) {
                    uint16_t bit = (uint16_t)(1u << t3.e[P5[i3][c]]);
                    if (b2[c] & bit) { ok3 = false; break; }
                    uint16_t m = b2[c] | bit;
                    if (!is_forest4_6[m]) { ok3 = false; break; }
                    cuts[c] = forest4_cut[m];
                }
                if (!ok3) continue;
                uint8_t ms[5];
                for (int k = 0; k < 5; ++k) {
                    int e = t4.e[k];
                    uint8_t mask = 0;
                    for (int c = 0; c < 5; ++c) mask |= (uint8_t)(((cuts[c] >> e) & 1u) << c);
                    ms[k] = mask;
                }
                if (has_matching_5(ms[0], ms[1], ms[2], ms[3], ms[4])) return true;
            }
        }
    }
    return false;
}

int main(int argc, char** argv) {
    int min_orbit = (argc > 1) ? std::atoi(argv[1]) : 0;
    int max_orbit = (argc > 2) ? std::atoi(argv[2]) : 5;
    int n_threads = (argc > 3) ? std::atoi(argv[3]) : 32;
#ifdef _OPENMP
    omp_set_num_threads(n_threads);
#else
    n_threads = 1;
#endif

    for (int m = 0; m < 32; ++m) {
        uint32_t s0 = 0, s4 = 0;
        for (int b = 0; b < 5; ++b) {
            if ((m >> b) & 1) {
                s0 |= (1u << (1u << b));
                s4 |= (1u << (31 ^ (1u << b)));
            }
        }
        STEP0[m] = s0;
        STEP4_MASK[m] = s4;
    }

    int perm[5] = {0,1,2,3,4};
    int pi = 0;
    do {
        for (int k = 0; k < 5; ++k) P5[pi][k] = (uint8_t)perm[k];
        pi++;
    } while (std::next_permutation(perm, perm + 5));

    std::vector<Tree6> raw_trees;
    for (uint16_t m = 0; m < 32768; ++m) {
        int pc = __builtin_popcount(m);
        is_tree6[m] = is_forest3_6[m] = is_forest4_6[m] = false;
        forest4_cut[m] = 0;
        if (pc < 3 || pc > 5) continue;
        int par[6] = {0,1,2,3,4,5};
        auto find = [&](int x){ while (par[x] != x) x = par[x]; return x; };
        bool acyclic = true;
        for (int e = 0; e < 15; ++e) if ((m >> e) & 1) {
            int a = find(EU6[e]), b = find(EV6[e]);
            if (a == b) { acyclic = false; break; }
            par[a] = b;
        }
        if (!acyclic) continue;
        if (pc == 3) is_forest3_6[m] = true;
        else if (pc == 4) {
            is_forest4_6[m] = true;
            uint16_t cut = 0;
            for (int e = 0; e < 15; ++e) {
                if (find(EU6[e]) != find(EV6[e])) cut |= (uint16_t)(1u << e);
            }
            forest4_cut[m] = cut;
        } else if (pc == 5) {
            is_tree6[m] = true;
            Tree6 t; t.mask = m;
            for (int v = 0; v < 6; ++v) t.deg[v] = 0;
            int k = 0;
            for (int e = 0; e < 15; ++e) if ((m >> e) & 1) {
                t.e[k++] = (uint8_t)e;
                t.deg[EU6[e]]++; t.deg[EV6[e]]++;
            }
            raw_trees.push_back(t);
        }
    }
    const int N = (int)raw_trees.size();

    int edge_id[6][6];
    for (int e = 0; e < 15; ++e) edge_id[EU6[e]][EV6[e]] = edge_id[EV6[e]][EU6[e]] = e;
    std::vector<int> mask_to_raw(32768, -1);
    for (int i = 0; i < N; ++i) mask_to_raw[raw_trees[i].mask] = i;

    std::vector<std::vector<int>> s6_raw;
    int vp[6] = {0,1,2,3,4,5};
    do {
        std::vector<int> tp(N);
        for (int i = 0; i < N; ++i) {
            uint16_t nm = 0;
            for (int k = 0; k < 5; ++k) {
                int e = raw_trees[i].e[k];
                nm |= (uint16_t)(1u << edge_id[vp[EU6[e]]][vp[EV6[e]]]);
            }
            tp[i] = mask_to_raw[nm];
        }
        s6_raw.push_back(std::move(tp));
    } while (std::next_permutation(vp, vp + 6));

    std::vector<bool> seen(N, false);
    std::vector<std::vector<int>> orbits;
    for (int i = 0; i < N; ++i) {
        if (seen[i]) continue;
        std::vector<int> orb;
        for (const auto& tp : s6_raw) {
            int y = tp[i];
            if (!seen[y]) { seen[y] = true; orb.push_back(y); }
        }
        std::sort(orb.begin(), orb.end());
        orbits.push_back(std::move(orb));
    }
    std::sort(orbits.begin(), orbits.end(), [](const auto& a, const auto& b){ return a.size() < b.size(); });

    std::vector<Tree6> trees;
    std::vector<int> raw_to_new(N, -1);
    std::vector<int> orb_start;
    for (size_t c = 0; c < orbits.size(); ++c) {
        orb_start.push_back((int)trees.size());
        for (int r_idx : orbits[c]) {
            raw_to_new[r_idx] = (int)trees.size();
            trees.push_back(raw_trees[r_idx]);
        }
    }
    std::vector<std::vector<int>> s6(s6_raw.size(), std::vector<int>(N));
    for (size_t g = 0; g < s6_raw.size(); ++g) {
        for (int r = 0; r < N; ++r) s6[g][raw_to_new[r]] = raw_to_new[s6_raw[g][r]];
    }

    auto t_global = std::chrono::steady_clock::now();
    std::atomic<uint64_t> grand_checked{0}, grand_skipped_deg5{0}, grand_fallback{0}, grand_failed{0};

    for (int c = min_orbit; c <= max_orbit && c < (int)orbits.size(); ++c) {
        int t0 = orb_start[c];
        std::vector<std::vector<int>> aut;
        for (const auto& tp : s6) if (tp[t0] == t0) aut.push_back(tp);

        std::vector<bool> s1(N, false);
        std::vector<int> local_trees;
        std::vector<int> aut_orb_start;
        for (int u = t0; u < N; ++u) {
            if (s1[u]) continue;
            aut_orb_start.push_back((int)local_trees.size());
            for (const auto& tp : aut) {
                int y = tp[u];
                if (y >= t0 && !s1[y]) { s1[y] = true; local_trees.push_back(y); }
            }
        }
        int M = (int)local_trees.size();
        int n_aorb = (int)aut_orb_start.size();
        std::vector<Tree6> LT(M);
        for (int i = 0; i < M; ++i) LT[i] = trees[local_trees[i]];

        std::vector<std::pair<int,int>> tasks;
        for (int o = 0; o < n_aorb; ++o) {
            int i1 = aut_orb_start[o];
            for (int i2 = i1; i2 < M; ++i2) tasks.push_back({i1, i2});
        }

        auto t_orb = std::chrono::steady_clock::now();
        std::atomic<uint64_t> orb_checked{0}, orb_deg5{0}, orb_fb{0}, orb_fail{0};
        std::cout << "Running Orbit " << c << " (t0=" << t0 << ", |Aut|=" << aut.size()
                  << ", M=" << M << ", Aut-orbits=" << n_aorb << ", tasks=" << tasks.size()
                  << ", threads=" << n_threads << ")..." << std::flush;

        const Tree6 T0 = trees[t0];

#ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic, 32)
#endif
        for (size_t ti = 0; ti < tasks.size(); ++ti) {
            int i1 = tasks[ti].first;
            int i2 = tasks[ti].second;
            const Tree6& T1 = LT[i1];
            const Tree6& T2 = LT[i2];
            uint8_t d012[6];
            for (int v = 0; v < 6; ++v) d012[v] = (uint8_t)(T0.deg[v] + T1.deg[v] + T2.deg[v]);

            B2Cache bc;
            bool b2_built = false;

            uint64_t lc = 0, ld5 = 0, lfb = 0, lfail = 0;
            CutCache cc;
            for (int i3 = i2; i3 < M; ++i3) {
                const Tree6& T3 = LT[i3];
                uint8_t leaf4_mask = 0;
                for (int v = 0; v < 6; ++v) {
                    if ((uint8_t)(d012[v] + T3.deg[v]) == 4) leaf4_mask |= (uint8_t)(1u << v);
                }

                bool stage1_built = false;
                bool stage2_built = false;
                for (int i4 = i3; i4 < M; ++i4) {
                    lc++;
                    const Tree6& T4 = LT[i4];
                    if (leaf4_mask) {
                        bool has_deg5 = false;
                        for (int v = 0; v < 6; ++v) {
                            if (((leaf4_mask >> v) & 1) && T4.deg[v] == 1) { has_deg5 = true; break; }
                        }
                        if (has_deg5) { ld5++; continue; }
                    }

                    if (!stage1_built) {
                        if (!b2_built) { build_b2_cache(T0, T1, T2, bc); b2_built = true; }
                        cc.count = 0; cc.next_bi = 0;
                        expand_cut_cache(bc, T3, cc, 2);
                        stage1_built = true;
                    }

                    const uint8_t* e4 = T4.e;
                    bool ok = false;
                    for (int k = 0; k < cc.count; ++k) {
                        const uint8_t* ecm = cc.ecm[k];
                        if (has_matching_5(ecm[e4[0]], ecm[e4[1]], ecm[e4[2]], ecm[e4[3]], ecm[e4[4]])) {
                            ok = true; break;
                        }
                    }
                    if (!ok) {
                        if (!stage2_built) {
                            int prev = cc.count;
                            expand_cut_cache(bc, T3, cc, MAX_CACHED);
                            stage2_built = true;
                            for (int k = prev; k < cc.count; ++k) {
                                const uint8_t* ecm = cc.ecm[k];
                                if (has_matching_5(ecm[e4[0]], ecm[e4[1]], ecm[e4[2]], ecm[e4[3]], ecm[e4[4]])) {
                                    ok = true; break;
                                }
                            }
                        }
                    }
                    if (!ok) {
                        lfb++;
                        if (!solve_k6_full(T0, T1, T2, T3, T4)) {
                            lfail++;
#ifdef _OPENMP
                            #pragma omp critical
#endif
                            {
                                std::cout << "\nCOUNTEREXAMPLE FOUND! orbit=" << c
                                          << " trees=(" << t0 << "," << local_trees[i1]
                                          << "," << local_trees[i2] << "," << local_trees[i3]
                                          << "," << local_trees[i4] << ")" << std::endl;
                            }
                        }
                    }
                }
            }
            orb_checked += lc;
            orb_deg5 += ld5;
            orb_fb += lfb;
            orb_fail += lfail;
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_orb).count();
        std::cout << " DONE: checked=" << orb_checked.load()
                  << " (deg5_skip=" << orb_deg5.load() << ", fb=" << orb_fb.load()
                  << ", FAIL=" << orb_fail.load() << ") in " << dt << "s ("
                  << (orb_checked.load() / (dt * 1e6)) << "M/s)" << std::endl;
        grand_checked += orb_checked.load();
        grand_skipped_deg5 += orb_deg5.load();
        grand_fallback += orb_fb.load();
        grand_failed += orb_fail.load();
    }
    double dt_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_global).count();
    std::cout << "============================================================" << std::endl;
    std::cout << "[K_6 EXACT SUMMARY orbits " << min_orbit << ".." << max_orbit << "] checked=" << grand_checked.load()
              << " deg5_skip=" << grand_skipped_deg5.load()
              << " fb=" << grand_fallback.load()
              << " FAIL=" << grand_failed.load()
              << " time=" << dt_all << "s" << std::endl;
    return (grand_failed.load() == 0) ? 0 : 1;
}
