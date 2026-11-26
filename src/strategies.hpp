#pragma once

#include "snake_core.hpp"
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <vector>

struct TrialStats {
    int64_t moves = 0;
    double wall_sec = 0.0;
    int64_t resets = 0;
    int64_t raids_ok = 0;
    double avg_raid_blocks = 0.0;
    double avg_U_cells = 0.0;
    int64_t geom_fails = 0;
    int64_t rescue_triggers = 0;
    double decile_n[10] = {0};
};

// Precomputed comb Hamiltonian cycle for fast O(1) cycle-based baselines
struct CombCycle {
    int n, N;
    std::vector<int> cyc;
    std::vector<int> pos;
    std::vector<int> next_on_cyc;

    explicit CombCycle(const SnakeGame& g_proto) : n(g_proto.n), N(g_proto.N), cyc(N), pos(N), next_on_cyc(N) {
        auto tree = g_proto.make_comb_tree();
        int cur = 0;
        for (int i = 0; i < N; ++i) {
            cyc[i] = cur;
            pos[cur] = i;
            int e = g_proto.tbl_edge[cur];
            cur = (e >= 0 && tree[e]) ? g_proto.tbl_cross[cur] : g_proto.tbl_turn[cur];
        }
        for (int i = 0; i < N; ++i) {
            next_on_cyc[cyc[i]] = cyc[(i + 1 == N) ? 0 : i + 1];
        }
    }
};

// -----------------------------------------------------------------------------
// Strategy 0: Fixed Hamiltonian Cycle (Comb Spanning Tree) on UltraSnakeGame
// -----------------------------------------------------------------------------
inline TrialStats run_fixed_cycle(const SharedGridTables& tbl, const CombCycle& cc, uint64_t seed) {
    auto t0 = std::chrono::steady_clock::now();
    UltraSnakeGame g(tbl, seed);
    while (!g.won()) {
        g.step_fast(cc.next_on_cyc[g.head()]);
    }
    assert(g.won());
    TrialStats st;
    st.moves = g.moves;
    st.wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    for (int d = 0; d < 10; ++d) {
        st.decile_n[d] = (g.decile_apples[d] > 0)
                             ? (static_cast<double>(g.decile_moves[d]) / g.decile_apples[d]) / g.n
                             : 0.0;
    }
    return st;
}

// -----------------------------------------------------------------------------
// Strategy 1 & 2: Perturbed Cycle with Safe Greedy Shortcuts
//   cutoff = 0.5  -> Tapsell Cycle + 50% Cutoff Shortcuts (Tapsell 2015)
//   cutoff = 1.0  -> Unbounded Cycle Shortcuts (100% Cutoff ablation)
// -----------------------------------------------------------------------------
inline TrialStats run_cycle_shortcuts(const SharedGridTables& tbl, const CombCycle& cc,
                                      uint64_t seed, double cutoff) {
    auto t0 = std::chrono::steady_clock::now();
    UltraSnakeGame g(tbl, seed);
    const int n = g.n;
    const int N = g.N;
    const int limit_len = static_cast<int>(std::round(cutoff * N));

    auto cyc_dist = [N](int a, int b) -> int {
        int d = b - a;
        if (d < 0) d += N;
        return d;
    };

    while (!g.won()) {
        int h = g.head();
        int best_nxt = cc.next_on_cyc[h];

        if (g.len < limit_len) {
            int ph = cc.pos[h];
            int pt = cc.pos[g.tail()];
            int pa = cc.pos[g.apple];
            int dist_h_to_t = (g.len == 1) ? N : cyc_dist(ph, pt);
            int dist_h_to_a = cyc_dist(ph, pa);

            // Only attempt shortcuts if we have slack ahead before tail
            if (dist_h_to_t > 2 && dist_h_to_a > 1) {
                int hr = h / n, hc = h % n;
                int best_rem = dist_h_to_a - 1;
                for (int d = 0; d < 4; ++d) {
                    int nr = hr + DR[d], nc = hc + DC[d];
                    if (nr < 0 || nr >= n || nc < 0 || nc >= n) continue;
                    int nxt = nr * n + nc;
                    if (g.occ[nxt]) continue; // never shortcut into occupied cell (canonical fallback handles vacating tail)
                    int pn = cc.pos[nxt];
                    int step_fwd = cyc_dist(ph, pn);
                    int slack = (nxt == g.apple) ? 2 : 1;
                    if (step_fwd <= 1 || step_fwd > dist_h_to_t - slack) continue;
                    if (step_fwd > dist_h_to_a) continue;
                    int rem = dist_h_to_a - step_fwd;
                    if (rem < best_rem) {
                        best_rem = rem;
                        best_nxt = nxt;
                    }
                }
            }
        }
        g.step_fast(best_nxt);
    }
    assert(g.won());
    TrialStats st;
    st.moves = g.moves;
    st.wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    for (int d = 0; d < 10; ++d) {
        st.decile_n[d] = (g.decile_apples[d] > 0)
                             ? (static_cast<double>(g.decile_moves[d]) / g.decile_apples[d]) / g.n
                             : 0.0;
    }
    return st;
}

// -----------------------------------------------------------------------------
// Strategy 3: Dynamic Spanning-Tree / BFS Repair (DHCR-style)
//   Re-plans a shortest free-block BFS path to each new apple and repairs a
//   compatible 2x2 block spanning tree via Kruskal DSU honoring all binding
//   body decisions (cross_cnt / turn_cnt) — 100% win guarantee, O(N)/apple CPU.
// -----------------------------------------------------------------------------
inline TrialStats run_dhcr_repair(int n, uint64_t seed) {
    auto t0 = std::chrono::steady_clock::now();
    SnakeGame g(n, seed);
    const int m = g.m;
    const int M = g.M;
    DSU dsu(M);
    std::vector<uint8_t> tree = g.make_comb_tree();
    std::vector<uint8_t> pref(g.num_edges, 0);
    std::vector<int> bfs_par(M, -1);
    std::vector<int> bfs_vis(M, 0);
    std::vector<int> q;
    q.reserve(M);
    int vis_id = 0;

    auto eid = [&](int u, int v) {
        int uR = u / m, uC = u % m, vR = v / m, vC = v % m;
        if (uR == vR) return g.edge_h(uR, std::min(uC, vC));
        return g.edge_v(std::min(uR, vR), uC);
    };

    auto replan = [&]() {
        int hb = g.tbl_blk[g.head()];
        int ab = g.tbl_blk[g.apple];
        if (hb == ab) return;
        vis_id++;
        q.clear();
        q.push_back(hb);
        bfs_vis[hb] = vis_id;
        bfs_par[hb] = -1;
        bool found = false;
        for (size_t qi = 0; qi < q.size() && !found; ++qi) {
            int u = q[qi];
            int uR = u / m, uC = u % m;
            for (int d = 0; d < 4; ++d) {
                int vR = uR + DR[d], vC = uC + DC[d];
                if (vR < 0 || vR >= m || vC < 0 || vC >= m) continue;
                int v = vR * m + vC;
                if (bfs_vis[v] == vis_id) continue;
                int e = eid(u, v);
                if (g.turn_cnt[e] > 0) continue; // edge forbidden by live body
                if (v != ab && g.block_occ[v] == 4) continue;
                bfs_vis[v] = vis_id;
                bfs_par[v] = u;
                if (v == ab) { found = true; break; }
                q.push_back(v);
            }
        }
        std::fill(pref.begin(), pref.end(), 0);
        if (found) {
            int cur = ab;
            while (bfs_par[cur] != -1) {
                int p = bfs_par[cur];
                pref[eid(p, cur)] = 1;
                cur = p;
            }
        }
        std::vector<uint8_t> cand;
        if (g.build_compatible_tree(cand, pref, dsu)) {
            tree.swap(cand);
        }
    };

    replan();
    while (!g.won()) {
        int h = g.head();
        int e = g.tbl_edge[h];
        int nxt = (e >= 0 && tree[e]) ? g.tbl_cross[h] : g.tbl_turn[h];
        if (g.step(nxt) && !g.won()) {
            replan();
        }
    }
    assert(g.won());
    TrialStats st;
    st.moves = g.moves;
    st.wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    for (int d = 0; d < 10; ++d) {
        st.decile_n[d] = (g.decile_apples[d] > 0)
                             ? (static_cast<double>(g.decile_moves[d]) / g.decile_apples[d]) / g.n
                             : 0.0;
    }
    return st;
}

// -----------------------------------------------------------------------------
// Fixed-Master Zero-Sweep Tree-Raid Layout (R = 1, T-capped core)
// -----------------------------------------------------------------------------
struct MasterLayout {
    int m, M;
    int core_bridge_edge = -1;
    int core_bridge_outer_blk = -1;

    std::vector<uint8_t> is_core;
    std::vector<uint8_t> is_outer;
    std::vector<int> outer_ring;
    std::vector<int> outer_pos;
    std::vector<int> rib_parent;
    std::vector<int> rib_child;
    std::vector<int> rib_root_idx;
    std::vector<int> rib_depth;
    std::vector<int> rib_dir_in;
    std::vector<uint8_t> rib_hits_core;

    std::vector<uint8_t> T_master;
    std::vector<uint8_t> master_can_cross;
    int core_blocks = 0;

    MasterLayout(const SnakeGame& g, int margin_req) : m(g.m), M(g.M) {
        assert(m >= 6); // Requires n >= 12 for interior H-shaped (T-capped) core
        const int margin = std::max(2, std::min(m / 6, margin_req));

        is_core.assign(M, 0);
        is_outer.assign(M, 0);
        outer_pos.assign(M, -1);
        rib_parent.assign(M, -1);
        rib_child.assign(M, -1);
        rib_root_idx.assign(M, -1);
        rib_depth.assign(M, -1);
        rib_dir_in.assign(M, -1);
        T_master.assign(g.num_edges, 0);

        auto bid = [&](int r, int c) { return r * m + c; };
        auto eid = [&](int u, int v) {
            int uR = u / m, uC = u % m, vR = v / m, vC = v % m;
            if (uR == vR) return g.edge_h(uR, std::min(uC, vC));
            return g.edge_v(std::min(uR, vR), uC);
        };

        // Matches Paper Section 2.1 and Lean GridMaster.lean:
        // y0 = floor(m/2), c_spine = margin, c_tip = m - 1 - margin, caps in [margin, m - 1 - margin].
        const int y0 = m / 2;
        const int c_spine = margin;
        const int c_tip = m - 1 - margin;
        const int cap_lo = margin;
        const int cap_hi = m - 1 - margin;

        // 1. Interior T-capped core T_core
        for (int c = c_spine; c <= c_tip; ++c) is_core[bid(y0, c)] = 1;
        for (int r = cap_lo; r <= cap_hi; ++r) {
            is_core[bid(r, c_spine)] = 1;
            is_core[bid(r, c_tip)] = 1;
        }

        // 2. Outer CCW perimeter path Gamma_outer
        auto push_outer = [&](int r, int c) {
            int b = bid(r, c);
            assert(!is_outer[b] && !is_core[b]);
            is_outer[b] = 1;
            outer_pos[b] = static_cast<int>(outer_ring.size());
            outer_ring.push_back(b);
        };
        for (int c = m - 1; c >= 0; --c) push_outer(0, c);
        for (int r = 1; r <= m - 1; ++r) push_outer(r, 0);
        for (int c = 1; c <= m - 1; ++c) push_outer(m - 1, c);
        for (int r = m - 2; r >= 1; --r) push_outer(r, m - 1);

        int P = static_cast<int>(outer_ring.size());
        rib_hits_core.assign(P, 0);

        DSU dsu(M);
        for (int i = 0; i < P - 1; ++i) {
            int u = outer_ring[i], v = outer_ring[i + 1];
            bool ok = dsu.unite(u, v);
            assert(ok);
            T_master[eid(u, v)] = 1;
        }

        // 3. Straight perpendicular ribs (vertical first, then horizontal)
        auto trace_rib = [&](int root_b, int dir) {
            int ridx = outer_pos[root_b];
            int cr = root_b / m, cc = root_b % m;
            int len = 0;
            bool hits_core = false;
            while (true) {
                cr += DR[dir];
                cc += DC[dir];
                if (cr < 0 || cr >= m || cc < 0 || cc >= m) break;
                int nb = bid(cr, cc);
                if (is_core[nb]) { hits_core = true; break; }
                if (is_outer[nb] || rib_root_idx[nb] >= 0) break;
                len++;
            }
            if (len == 0) return;
            int cur = root_b;
            cr = root_b / m;
            cc = root_b % m;
            for (int d = 1; d <= len; ++d) {
                cr += DR[dir];
                cc += DC[dir];
                int nb = bid(cr, cc);
                rib_parent[nb] = cur;
                if (cur != root_b) rib_child[cur] = nb;
                rib_root_idx[nb] = ridx;
                rib_depth[nb] = d;
                rib_dir_in[nb] = dir;
                bool ok = dsu.unite(cur, nb);
                assert(ok);
                T_master[eid(cur, nb)] = 1;
                cur = nb;
            }
            rib_hits_core[ridx] = hits_core ? 1 : 0;
        };

        for (int c = c_spine; c <= c_tip; ++c) trace_rib(bid(0, c), 2);
        for (int c = c_spine; c <= c_tip; ++c) trace_rib(bid(m - 1, c), 0);
        for (int r = 1; r <= m - 2; ++r) trace_rib(bid(r, 0), 1);
        for (int r = 1; r <= m - 2; ++r) trace_rib(bid(r, m - 1), 3);

        // 4. Internal edges of T_core
        for (int e = 0; e < g.num_edges; ++e) {
            auto [u, v] = g.edge_endpoints(e);
            if (is_core[u] && is_core[v]) {
                if (dsu.unite(u, v)) T_master[e] = 1;
            }
        }

        // 5. Unique bridge edge connecting T_core
        {
            int u = bid(y0, c_spine - 1);
            int v = bid(y0, c_spine);
            int e = eid(u, v);
            bool ok = dsu.unite(u, v);
            assert(ok);
            T_master[e] = 1;
            core_bridge_edge = e;
            core_bridge_outer_blk = u;
        }

        master_can_cross.assign(g.N, 0);
        for (int cell = 0; cell < g.N; ++cell) {
            int e = g.tbl_edge[cell];
            if (e >= 0 && T_master[e]) master_can_cross[cell] = 1;
        }

        for (int b = 0; b < M; ++b) {
            if (is_core[b]) core_blocks++;
            if (is_outer[b]) rib_depth[b] = 0;
        }
    }
};

struct TreeRaidConfig {
    bool two_pass_flush = false;
    bool use_len_cap = false;
    bool use_dynamic_K = false;
    bool use_warmup = false;
    double c_K = 2.5;
    double len_cap_ratio = 0.90;
    double epoch_U_ratio = 0.70;
    double raid_U_ratio = 0.75;
    double endgame_coeff = 0.6;
    int min_endgame_m_mult = 16;
    int core_endgame_mult = 24;
};

// -----------------------------------------------------------------------------
// Strategy 5 & 6: Fixed-Master Zero-Sweep Tree-Raid Epoch
//   Includes O(1) Theorem 3.4 deterministic T_rescue Pass-1 guard.
//   Template flag AdversarialRescueTest forces apples ahead of the head on C_out
//   during Pass 1 and rescue so `make test` exercises the rescue path directly.
// -----------------------------------------------------------------------------
template <bool AdversarialRescueTest = false>
inline TrialStats run_tree_raid(const SharedGridTables& tbl, const MasterLayout& lay,
                                uint64_t seed, const TreeRaidConfig& cfg) {
    auto t0 = std::chrono::steady_clock::now();
    UltraSnakeGame g(tbl, seed);
    const int m = g.m;
    const int N = g.N;
    const int M = g.M;
    TrialStats st;

    int F_switch = std::max({cfg.min_endgame_m_mult * m, cfg.core_endgame_mult * lay.core_blocks,
                             static_cast<int>(std::ceil(cfg.endgame_coeff * std::pow(static_cast<double>(N), 5.0 / 6.0)))});
    F_switch = std::min(F_switch, N / 3);
    int L_warm = cfg.use_warmup ? std::min(N / 4, 8 * m) : 0;
    const double N_quarter = std::pow(static_cast<double>(N), 0.25);

    std::vector<uint8_t> in_U(M, 0);
    std::vector<uint8_t> in_U_raid(M, 0); // 1 iff block in U \ T_core (for O(1) occ_U_raids maintenance)
    int U_blocks = 0;
    int occ_U_raids = 0;
    for (int b = 0; b < M; ++b) {
        if (lay.is_core[b]) { in_U[b] = 1; U_blocks++; }
    }

    std::vector<uint8_t> raid_edge_flag(tbl.num_edges, 0);
    std::vector<uint8_t> rescue_edge_flag(tbl.num_edges, 0);
    std::vector<uint8_t> is_epoch_launch(M, 0);
    std::vector<int> epoch_launch_blocks;
    std::vector<int> vis_tag(M, 0);
    int cur_tag = 0;

    auto bid = [&](int r, int c) { return r * m + c; };
    auto eid = [&](int u, int v) {
        int uR = u / m, uC = u % m, vR = v / m, vC = v % m;
        if (uR == vR) return uR * (m - 1) + std::min(uC, vC);
        return tbl.h_edges + std::min(uR, vR) * m + uC;
    };

    auto do_step = [&](int nxt) -> bool {
        int tcell = g.tail();
        bool ate = g.step_fast(nxt);
        if (!ate) occ_U_raids -= in_U_raid[tbl.tbl_blk[tcell]];
        occ_U_raids += in_U_raid[tbl.tbl_blk[nxt]];
        return ate;
    };

    auto step_master = [&](bool skip_U) -> bool {
        int h = g.head();
        int nxt = (lay.master_can_cross[h] && (!skip_U || !in_U[tbl.tbl_cross_blk[h]]))
                      ? tbl.tbl_cross[h]
                      : tbl.tbl_turn[h];
        return do_step(nxt);
    };

    auto raid_cell_free = [&](int b) -> bool {
        return lay.rib_root_idx[b] >= 0 && !lay.is_outer[b] && !lay.is_core[b] &&
               !in_U[b] && !is_epoch_launch[b] && g.block_occ[b] == 0;
    };

    auto check_launch_cell = [&]() -> int {
        int h = g.head();
        int hb = tbl.tbl_blk[h];
        if (lay.rib_depth[hb] < 1 || lay.rib_root_idx[hb] < 0 || !lay.rib_hits_core[lay.rib_root_idx[hb]])
            return -1;
        int din = lay.rib_dir_in[hb];
        int q_ccw = (din + 1) & 3;
        if (tbl.tbl_quad[h] != q_ccw) return -1;
        int r = hb / m, c = hb % m;
        int ur = r + DR[din], uc = c + DC[din];
        int fr = r + DR[q_ccw], fc = c + DC[q_ccw];
        if (ur < 0 || ur >= m || uc < 0 || uc >= m || !in_U[bid(ur, uc)]) return -1;
        if (fr < 0 || fr >= m || fc < 0 || fc >= m) return -1;
        if (!raid_cell_free(bid(fr, fc))) return -1;
        return q_ccw;
    };

    int64_t epoch_start_move = 0;
    int epoch_start_len = 1;
    int epoch_raids = 0;
    int epoch_K_cap = std::max(4, static_cast<int>(std::round(cfg.c_K * N_quarter)));
    std::vector<int> epoch_raid_blocks;
    std::vector<int> epoch_raid_edges;
    bool rescued_to_end = false;

    auto update_epoch_K = [&]() {
        if (cfg.use_dynamic_K) {
            double m0 = static_cast<double>(std::min(g.len, N - g.len));
            epoch_K_cap = std::max(1, static_cast<int>(std::floor(cfg.c_K * std::sqrt(m0) / N_quarter)));
        }
    };

    auto start_epoch_window = [&]() {
        epoch_start_move = g.moves;
        epoch_start_len = g.len;
        epoch_raids = 0;
        update_epoch_K();
    };

    auto run_rescue_to_win = [&]() {
        // Theorem 3.4: T_rescue = (T_master \ U_k) U (union of S_i), then graft T_core at e_bridge
        st.rescue_triggers++;
        rescued_to_end = true;
        for (int e = 0; e < tbl.num_edges; ++e) rescue_edge_flag[e] = 0;
        for (int cell = 0; cell < N; ++cell) {
            int e = tbl.tbl_edge[cell];
            if (e >= 0 && lay.master_can_cross[cell] && !in_U[tbl.tbl_blk[cell]] && !in_U[tbl.tbl_cross_blk[cell]]) {
                rescue_edge_flag[e] = 1;
            }
        }
        for (int e : epoch_raid_edges) rescue_edge_flag[e] = 1;

        bool grafted_core = false;
        while (!g.won()) {
            int h = g.head();
            if (!grafted_core && tbl.tbl_blk[h] == lay.core_bridge_outer_blk &&
                tbl.tbl_edge[h] == lay.core_bridge_edge) {
                for (int e = 0; e < tbl.num_edges; ++e) {
                    if (lay.T_master[e]) {
                        // enable core internal edges and bridge edge
                        int uR, uC, vR, vC;
                        if (e < tbl.h_edges) {
                            uR = e / (m - 1); uC = e % (m - 1); vR = uR; vC = uC + 1;
                        } else {
                            int ve = e - tbl.h_edges; uR = ve / m; uC = ve % m; vR = uR + 1; vC = uC;
                        }
                        int u = uR * m + uC, v = vR * m + vC;
                        if (lay.is_core[u] || lay.is_core[v]) rescue_edge_flag[e] = 1;
                    }
                }
                grafted_core = true;
            }
            int e = tbl.tbl_edge[h];
            int nxt = (e >= 0 && rescue_edge_flag[e]) ? tbl.tbl_cross[h] : tbl.tbl_turn[h];
            if constexpr (AdversarialRescueTest) {
                if (!g.occ[nxt]) g.apple = nxt;
            }
            g.step_fast(nxt);
        }
    };

    auto needs_rescue = [&]() -> bool {
        if (epoch_raid_blocks.empty()) return false;
        int f_outside = (N - 4 * U_blocks) - (g.len - occ_U_raids);
        return f_outside <= 1;
    };

    auto flush_and_reset = [&](bool eat_apple) {
        st.resets++;
        bool ate_target = !eat_apple;

        // Pass 1: flush all raid blocks along C(T_master \ U_k) with O(1) Theorem 3.4 rescue guard
        if (!epoch_raid_blocks.empty()) {
            int64_t need_adv = g.len;
            int64_t adv = 0;
            while (!g.won() && adv < need_adv) {
                if (needs_rescue()) {
                    run_rescue_to_win();
                    return;
                }
                if constexpr (AdversarialRescueTest) {
                    int h = g.head();
                    int nxt = (lay.master_can_cross[h] && !in_U[tbl.tbl_cross_blk[h]])
                                  ? tbl.tbl_cross[h]
                                  : tbl.tbl_turn[h];
                    if (!g.occ[nxt]) g.apple = nxt;
                }
                if (step_master(true)) ate_target = true;
                else adv++;
            }
            assert(occ_U_raids == 0);
            for (int b : epoch_raid_blocks) {
                in_U[b] = 0;
                in_U_raid[b] = 0;
            }
            for (int b : epoch_launch_blocks) is_epoch_launch[b] = 0;
            U_blocks = lay.core_blocks;
            epoch_raid_blocks.clear();
            epoch_raid_edges.clear();
            epoch_launch_blocks.clear();
            if (g.won() || N - g.len <= F_switch) return;
        }

        // Eat excluded apple if needed (entering T_core only if apple is in T_core)
        while (!g.won() && !ate_target) {
            if (N - g.len <= F_switch) return;
            int ab = tbl.tbl_blk[g.apple];
            if (lay.is_core[ab]) {
                while (!g.won()) {
                    if (step_master(false)) {
                        ate_target = true;
                        if (N - g.len <= F_switch) return;
                        break;
                    }
                }
                while (!g.won() && lay.is_core[tbl.tbl_blk[g.head()]]) {
                    if (step_master(false) && N - g.len <= F_switch) return;
                }
                int64_t need_adv = g.len, adv = 0;
                while (!g.won() && adv < need_adv) {
                    if (step_master(true)) {
                        if (N - g.len <= F_switch) return;
                    } else {
                        adv++;
                    }
                }
            } else {
                if (step_master(true)) ate_target = true;
            }
        }

        // Optional Pass 2 (exact Lemma 3.3 / Theorem 3.5 2-pass flush): align body strictly on C(T_master \ T_core)
        if (cfg.two_pass_flush && !g.won() && N - g.len > F_switch) {
            int64_t need_adv = g.len;
            int64_t adv = 0;
            while (!g.won() && adv < need_adv) {
                if (N - g.len <= F_switch) return;
                if (step_master(true)) {
                    if (N - g.len <= F_switch) return;
                } else {
                    adv++;
                }
            }
        }

        epoch_raids = 0;
        update_epoch_K();
    };

    auto execute_tree_raid = [&](const std::vector<int>& S_blocks, const std::vector<int>& S_edges) {
        for (int e : S_edges) raid_edge_flag[e] = 1;
        int expected_steps = 4 * static_cast<int>(S_blocks.size()) + 1;
        for (int step_i = 0; step_i < expected_steps && !g.won(); ++step_i) {
            int h = g.head();
            int e = tbl.tbl_edge[h];
            int nxt = (e >= 0 && raid_edge_flag[e]) ? tbl.tbl_cross[h] : tbl.tbl_turn[h];
            do_step(nxt);
        }
        for (int e : S_edges) raid_edge_flag[e] = 0;
    };

    auto advance_to_launch = [&](int& launch_dir, bool enforce_epoch_budget) {
        launch_dir = -1;
        int steps = 0;
        while (!g.won() && !rescued_to_end) {
            if (N - g.len <= F_switch) return;
            if (needs_rescue()) {
                run_rescue_to_win();
                return;
            }
            if (enforce_epoch_budget && cfg.use_len_cap &&
                (g.moves - epoch_start_move) >= static_cast<int64_t>(cfg.len_cap_ratio * epoch_start_len)) {
                return;
            }
            launch_dir = check_launch_cell();
            if (launch_dir >= 0) return;
            if (++steps >= N) return; // bounded to <= 1 full lap; caller flushes if no launch cell found
            step_master(true);
        }
    };

    std::vector<int> S_blocks, S_edges;
    S_blocks.reserve(4 * m);
    S_edges.reserve(4 * m);

    auto build_ccw_tree_raid = [&](int b_launch, int d_ccw, int ab) -> bool {
        S_blocks.clear();
        S_edges.clear();
        int f = N - g.len;
        if (lay.rib_depth[ab] < 1 || !raid_cell_free(ab)) return false;
        int target_root = lay.rib_root_idx[ab];
        if (target_root < 0 || !lay.rib_hits_core[target_root]) return false;

        cur_tag++;
        int r0 = b_launch / m, c0 = b_launch % m;
        int cr = r0 + DR[d_ccw], cc = c0 + DC[d_ccw];
        if (cr < 0 || cr >= m || cc < 0 || cc >= m) return false;
        int cb = bid(cr, cc);
        if (!raid_cell_free(cb)) return false;

        int max_by_free = std::max(0, (static_cast<int>(cfg.raid_U_ratio * f) / 4) - U_blocks - 2);
        int max_by_len = cfg.use_len_cap
                             ? std::max(0, static_cast<int>((cfg.len_cap_ratio * epoch_start_len - (g.moves - epoch_start_move)) / 4) - 2)
                             : M;
        int max_blocks = std::min(max_by_free, max_by_len);
        if (max_blocks < 2) return false;

        // Leave vis_tag[b_launch] unset and test `== b_launch` explicitly so Step 4 hanging
        // never silently skips b_launch (preserving rib-convexity (I2)).
        vis_tag[cb] = cur_tag;
        S_blocks.push_back(cb);
        S_edges.push_back(eid(b_launch, cb));

        int dir = d_ccw;
        bool reached = false;
        for (int step_i = 0; step_i < max_blocks; ++step_i) {
            if (lay.rib_root_idx[cb] == target_root) {
                if (lay.rib_depth[cb] > lay.rib_depth[ab]) {
                    int prev_b = cb;
                    int tmp = lay.rib_parent[cb];
                    while (true) {
                        if (tmp < 0 || tmp == b_launch || !raid_cell_free(tmp) || vis_tag[tmp] == cur_tag) {
                            st.geom_fails++;
                            return false;
                        }
                        vis_tag[tmp] = cur_tag;
                        S_blocks.push_back(tmp);
                        S_edges.push_back(eid(prev_b, tmp));
                        prev_b = tmp;
                        if (tmp == ab) break;
                        tmp = lay.rib_parent[tmp];
                    }
                }
                reached = true;
                break;
            }

            int chosen_d = -1;
            static constexpr int TRY_OFF[3] = {3, 0, 1};
            for (int k = 0; k < 3; ++k) {
                int nd = (dir + TRY_OFF[k]) & 3;
                int nr = cr + DR[nd], nc = cc + DC[nd];
                if (nr < 0 || nr >= m || nc < 0 || nc >= m) continue;
                int nb = bid(nr, nc);
                if (in_U[nb]) continue;

                if ((k == 0 || k == 1) && nb == lay.rib_child[cb]) {
                    int rd = (nd + 1) & 3;
                    int rr = nr + DR[rd], rc = nc + DC[rd];
                    if (rr >= 0 && rr < m && rc >= 0 && rc < m) {
                        int rb = bid(rr, rc);
                        if (in_U[rb] || vis_tag[rb] == cur_tag) continue;
                    }
                }

                if (nb == b_launch || !raid_cell_free(nb) || vis_tag[nb] == cur_tag) {
                    if (vis_tag[nb] == cur_tag) st.geom_fails++;
                    return false;
                }
                chosen_d = nd;
                break;
            }
            if (chosen_d < 0) { st.geom_fails++; return false; }

            int prev_cb = cb;
            dir = chosen_d;
            cr += DR[dir];
            cc += DC[dir];
            cb = bid(cr, cc);
            vis_tag[cb] = cur_tag;
            S_blocks.push_back(cb);
            S_edges.push_back(eid(prev_cb, cb));
        }

        if (!reached) return false;

        // Hang all rib_child chains for exact rib-convexity (I2)
        size_t base_sz = S_blocks.size();
        for (size_t i = 0; i < base_sz; ++i) {
            int cur = S_blocks[i];
            int ch = lay.rib_child[cur];
            while (ch >= 0 && !in_U[ch]) {
                if (ch == b_launch) return false; // cannot hang onto launch block without violating (I2)
                if (vis_tag[ch] == cur_tag) break;
                if (!raid_cell_free(ch)) return false;
                vis_tag[ch] = cur_tag;
                S_blocks.push_back(ch);
                S_edges.push_back(eid(cur, ch));
                if (static_cast<int>(S_blocks.size()) > max_blocks) return false;
                cur = ch;
                ch = lay.rib_child[cur];
            }
        }
        if (vis_tag[ab] != cur_tag) { st.geom_fails++; return false; }

        int plen = static_cast<int>(S_blocks.size());
        if (4 * (U_blocks + plen) > static_cast<int>(cfg.raid_U_ratio * f)) return false;
        if (cfg.use_len_cap &&
            (g.moves - epoch_start_move) + 4 * plen + 1 >= static_cast<int64_t>(cfg.len_cap_ratio * epoch_start_len)) {
            return false;
        }
        return true;
    };

    // Phase 1: Optional warm-up on C(T_master)
    while (!g.won() && g.len < L_warm) step_master(false);

    // Leave T_core and flush core cells
    while (!g.won() && lay.is_core[tbl.tbl_blk[g.head()]]) {
        if (N - g.len <= F_switch) break;
        step_master(false);
    }
    if (N - g.len > F_switch) {
        int64_t need_adv = g.len, adv = 0;
        while (!g.won() && adv < need_adv) {
            if (N - g.len <= F_switch) break;
            if (!step_master(true)) adv++;
        }
    }

    int launch_dir = -1;
    advance_to_launch(launch_dir, false);
    start_epoch_window();

    while (!g.won() && !rescued_to_end) {
        int f = N - g.len;
        if (f <= F_switch) {
            if (!epoch_raid_blocks.empty()) flush_and_reset(false);
            if (rescued_to_end) break;
            while (!g.won()) step_master(false);
            break;
        }

        bool epoch_budget_ok = (epoch_raids < epoch_K_cap) &&
                               (4 * U_blocks < static_cast<int>(cfg.epoch_U_ratio * f)) &&
                               (!cfg.use_len_cap || (g.moves - epoch_start_move) < static_cast<int64_t>(cfg.len_cap_ratio * epoch_start_len));

        bool did_raid = false;
        int hb = tbl.tbl_blk[g.head()];
        int ab = tbl.tbl_blk[g.apple];

        if (epoch_budget_ok && launch_dir >= 0 && build_ccw_tree_raid(hb, launch_dir, ab)) {
            if (!is_epoch_launch[hb]) {
                is_epoch_launch[hb] = 1;
                epoch_launch_blocks.push_back(hb);
            }
            for (int b : S_blocks) {
                in_U[b] = 1;
                in_U_raid[b] = 1;
                epoch_raid_blocks.push_back(b);
            }
            for (int e : S_edges) epoch_raid_edges.push_back(e);
            U_blocks += static_cast<int>(S_blocks.size());
            st.avg_U_cells += 4.0 * U_blocks;
            execute_tree_raid(S_blocks, S_edges);
            did_raid = true;
            epoch_raids++;
            st.raids_ok++;
            st.avg_raid_blocks += static_cast<double>(S_blocks.size());
        }

        if (g.won() || rescued_to_end) break;
        if (N - g.len <= F_switch) continue;

        if (did_raid) {
            advance_to_launch(launch_dir, true);
        } else {
            flush_and_reset(epoch_budget_ok);
            if (!g.won() && !rescued_to_end && N - g.len > F_switch) {
                advance_to_launch(launch_dir, false);
                epoch_start_move = g.moves;
                epoch_start_len = g.len;
            }
        }
    }

    assert(g.won());
    st.moves = g.moves;
    st.wall_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (st.raids_ok > 0) {
        st.avg_raid_blocks /= st.raids_ok;
        st.avg_U_cells /= st.raids_ok;
    }
    for (int d = 0; d < 10; ++d) {
        st.decile_n[d] = (g.decile_apples[d] > 0)
                             ? (static_cast<double>(g.decile_moves[d]) / g.decile_apples[d]) / g.n
                             : 0.0;
    }
    return st;
}
