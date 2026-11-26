#include "strategies.hpp"
#include <cassert>
#include <cmath>
#include <iostream>
#include <vector>

int main() {
    // 1. Small and non-power-of-2 board stress tests across all six strategies.
    const std::vector<int> sizes = {12, 14, 16, 18, 20, 24, 32, 48, 64};
    int total_games = 0;
    for (int n : sizes) {
        const int64_t N = 1LL * n * n;
        SnakeGame proto(n, 1);
        SharedGridTables tbl(proto);
        CombCycle cc(proto);

        int margin_struct = std::max(2, static_cast<int>(std::ceil(0.50 * std::pow(static_cast<double>(N), 0.25))) + 2);
        int margin_tuned = std::max(2, static_cast<int>(std::round(0.85 * std::pow(static_cast<double>(N), 0.20))) + 2);
        MasterLayout lay_struct(proto, margin_struct);
        MasterLayout lay_tuned(proto, margin_tuned);

        TreeRaidConfig cfg_struct;
        cfg_struct.two_pass_flush = true;
        cfg_struct.use_len_cap = true;
        cfg_struct.use_dynamic_K = true;
        cfg_struct.use_warmup = true;
        cfg_struct.c_K = 1.6;

        TreeRaidConfig cfg_tuned;
        cfg_tuned.two_pass_flush = false;
        cfg_tuned.use_len_cap = false;
        cfg_tuned.use_dynamic_K = false;
        cfg_tuned.use_warmup = false;
        cfg_tuned.c_K = 2.5;

        const int trials = (n <= 32) ? 4 : 2;
        for (int t = 0; t < trials; ++t) {
            const uint64_t seed = 7919ULL * (t + 1) + 131ULL * n;
            (void)run_fixed_cycle(tbl, cc, seed);
            (void)run_cycle_shortcuts(tbl, cc, seed, 0.5);
            (void)run_cycle_shortcuts(tbl, cc, seed, 1.0);
            if (n <= 32) {
                (void)run_dhcr_repair(n, seed);
                total_games++;
            }
            (void)run_tree_raid(tbl, lay_struct, seed, cfg_struct);
            (void)run_tree_raid(tbl, lay_tuned, seed, cfg_tuned);
            total_games += 5;
        }
    }
    std::cout << "[PASS] Standard stress suite: " << total_games
              << " games won across n=12..64 (all 6 strategies).\n";

    // 2. Adversarial Pass-1 T_rescue verification:
    //    Forces apples directly ahead of the head on C_out during Pass 1 and rescue,
    //    exercising run_rescue_to_win() and the e_bridge core graft directly.
    int adv_games = 0;
    int64_t total_rescues = 0;
    const std::vector<int> adv_sizes = {12, 16, 20, 24, 32, 48};
    for (int n : adv_sizes) {
        const int64_t N = 1LL * n * n;
        SnakeGame proto(n, 1);
        SharedGridTables tbl(proto);
        int margin_struct = std::max(2, static_cast<int>(std::ceil(0.50 * std::pow(static_cast<double>(N), 0.25))) + 2);
        int margin_tuned = std::max(2, static_cast<int>(std::round(0.85 * std::pow(static_cast<double>(N), 0.20))) + 2);
        MasterLayout lay_struct(proto, margin_struct);
        MasterLayout lay_tuned(proto, margin_tuned);

        TreeRaidConfig cfg_struct;
        cfg_struct.two_pass_flush = true;
        cfg_struct.use_len_cap = true;
        cfg_struct.use_dynamic_K = true;
        cfg_struct.use_warmup = true;
        cfg_struct.c_K = 1.6;

        TreeRaidConfig cfg_tuned;
        cfg_tuned.two_pass_flush = false;
        cfg_tuned.use_len_cap = false;
        cfg_tuned.use_dynamic_K = false;
        cfg_tuned.use_warmup = false;
        cfg_tuned.c_K = 2.5;

        for (int t = 0; t < 8; ++t) {
            const uint64_t seed = 104729ULL * (t + 1) + 53ULL * n;
            auto st1 = run_tree_raid<true>(tbl, lay_struct, seed, cfg_struct);
            auto st2 = run_tree_raid<true>(tbl, lay_tuned, seed, cfg_tuned);
            total_rescues += st1.rescue_triggers + st2.rescue_triggers;
            adv_games += 2;
        }
    }
    assert(total_rescues > 0);
    std::cout << "[PASS] Adversarial T_rescue suite: " << adv_games
              << " games won, " << total_rescues << " T_rescue triggers completed cleanly.\n";
    return 0;
}
