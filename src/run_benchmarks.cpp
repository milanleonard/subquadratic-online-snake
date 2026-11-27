#include "strategies.hpp"
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <string>
#include <vector>

struct RowSummary {
    std::string algo;
    int n, trials;
    int64_t N;
    double mean_moves, se_moves, norm_n2, loc_exp;
    double mean_wall_s, se_wall_s, m_moves_per_s;
    double resets, raids, raid_b, avg_U;
    int64_t geom_fails, rescues;
    double dec[10];
};

RowSummary run_suite_row(const std::string& algo, int n, int trials,
                         double prev_N, double prev_mean) {
    int64_t N = 1LL * n * n;
    SnakeGame g_proto(n, 1);
    SharedGridTables tbl(g_proto);

    std::unique_ptr<CombCycle> cc;
    std::unique_ptr<MasterLayout> lay;
    TreeRaidConfig cfg;

    if (algo == "fixed_cycle" || algo == "cycle_50" || algo == "cycle_100") {
        cc = std::make_unique<CombCycle>(g_proto);
    } else if (algo == "tree_raid_proved") {
        int margin_req = std::max(2, static_cast<int>(std::ceil(0.50 * std::pow(static_cast<double>(N), 0.25))) + 2);
        lay = std::make_unique<MasterLayout>(g_proto, margin_req);
        cfg.two_pass_flush = true;
        cfg.use_len_cap = true;
        cfg.use_dynamic_K = true;
        cfg.use_warmup = true;
        cfg.c_K = 1.6;
    } else if (algo == "tree_raid_tuned") {
        int margin_req = std::max(2, static_cast<int>(std::round(0.85 * std::pow(static_cast<double>(N), 0.20))) + 2);
        lay = std::make_unique<MasterLayout>(g_proto, margin_req);
        cfg.two_pass_flush = false;
        cfg.use_len_cap = false;
        cfg.use_dynamic_K = false;
        cfg.use_warmup = false;
        cfg.c_K = 2.5;
    }

    std::vector<TrialStats> res(trials);
    int n_threads = std::min(trials, 8);

    #pragma omp parallel for schedule(static, 1) num_threads(n_threads)
    for (int t = 0; t < trials; ++t) {
        uint64_t seed = 1000003ULL * (t + 1) + 97ULL * n;
        if (algo == "fixed_cycle") res[t] = run_fixed_cycle(tbl, *cc, seed);
        else if (algo == "cycle_50") res[t] = run_cycle_shortcuts(tbl, *cc, seed, 0.5);
        else if (algo == "cycle_100") res[t] = run_cycle_shortcuts(tbl, *cc, seed, 1.0);
        else if (algo == "dhcr_repair") res[t] = run_dhcr_repair(n, seed);
        else if (algo == "tree_raid_proved" || algo == "tree_raid_tuned")
            res[t] = run_tree_raid(tbl, *lay, seed, cfg);
        else assert(false);
    }

    RowSummary r{};
    r.algo = algo;
    r.n = n;
    r.N = N;
    r.trials = trials;

    for (int t = 0; t < trials; ++t) {
        r.mean_moves += static_cast<double>(res[t].moves);
        r.mean_wall_s += res[t].wall_sec;
        r.resets += static_cast<double>(res[t].resets);
        r.raids += static_cast<double>(res[t].raids_ok);
        r.raid_b += res[t].avg_raid_blocks;
        r.avg_U += res[t].avg_U_cells;
        r.geom_fails += res[t].geom_fails;
        r.rescues += res[t].rescue_triggers;
        for (int k = 0; k < 10; ++k) r.dec[k] += res[t].decile_n[k];
    }
    r.mean_moves /= trials;
    r.mean_wall_s /= trials;
    r.resets /= trials;
    r.raids /= trials;
    r.raid_b /= trials;
    r.avg_U /= trials;
    for (int k = 0; k < 10; ++k) r.dec[k] /= trials;

    double vm = 0.0, vw = 0.0;
    for (int t = 0; t < trials; ++t) {
        vm += (res[t].moves - r.mean_moves) * (res[t].moves - r.mean_moves);
        vw += (res[t].wall_sec - r.mean_wall_s) * (res[t].wall_sec - r.mean_wall_s);
    }
    r.se_moves = (trials > 1) ? std::sqrt(vm / (trials - 1) / trials) : 0.0;
    r.se_wall_s = (trials > 1) ? std::sqrt(vw / (trials - 1) / trials) : 0.0;
    r.norm_n2 = r.mean_moves / (static_cast<double>(N) * N);
    r.loc_exp = (prev_N > 0) ? std::log(r.mean_moves / prev_mean) / std::log(N / prev_N) : 0.0;
    r.m_moves_per_s = (r.mean_wall_s > 0.0) ? (r.mean_moves / r.mean_wall_s / 1e6) : 0.0;
    return r;
}

int main(int argc, char** argv) {
    std::string out_csv = (argc > 1) ? argv[1] : "results/benchmarks_run.csv";
    std::string only_algo = (argc > 2) ? argv[2] : "all";
    int only_n = (argc > 3) ? std::stoi(argv[3]) : 0;
    int override_trials = (argc > 4) ? std::stoi(argv[4]) : 0;

    // Warm up OpenMP thread pool before the first timed benchmark job.
    {
        SnakeGame warm_proto(16, 1);
        SharedGridTables warm_tbl(warm_proto);
        CombCycle warm_cc(warm_proto);
        #pragma omp parallel for schedule(static, 1) num_threads(8)
        for (int t = 0; t < 8; ++t) {
            (void)run_fixed_cycle(warm_tbl, warm_cc, 100ULL + t);
        }
    }

    struct Job {
        std::string algo;
        std::vector<std::pair<int, int>> sizes_trials; // (n, trials)
    };

    std::vector<Job> jobs = {
        {"fixed_cycle",      {{32, 16}, {64, 16}, {128, 16}, {256, 16}, {512, 8}, {1024, 8}}},
        {"cycle_50",         {{32, 16}, {64, 16}, {128, 16}, {256, 16}, {512, 8}, {1024, 8}}},
        {"cycle_100",        {{32, 16}, {64, 16}, {128, 16}, {256, 16}, {512, 8}}},
        {"dhcr_repair",      {{16, 16}, {32, 16}, {64, 16}, {128, 8}, {256, 8}}},
        {"tree_raid_proved", {{32, 16}, {64, 16}, {128, 16}, {256, 16}, {512, 8}, {1024, 8}}},
        {"tree_raid_tuned",  {{32, 16}, {64, 16}, {128, 16}, {256, 16}, {512, 8}, {1024, 8}}},
    };

    std::ofstream csv(out_csv);
    csv << "algo,n,N,trials,mean_moves,se_moves,moves_over_N2,loc_exp,"
           "mean_wall_s,se_wall_s,m_moves_per_s,resets,raids,raid_b,avg_U,geom_fails,rescues,"
           "d0,d1,d2,d3,d4,d5,d6,d7,d8,d9\n";

    std::cout << std::left << std::setw(18) << "algo"
              << std::setw(5) << "n"
              << std::setw(9) << "N"
              << std::setw(4) << "tr"
              << std::setw(15) << "mean_moves"
              << std::setw(11) << "se"
              << std::setw(8) << "/N^2"
              << std::setw(8) << "exp"
              << std::setw(10) << "wall_s/g"
              << std::setw(8) << "Mmv/s"
              << "mid_deciles(30-70 in n)" << std::endl;

    for (const auto& job : jobs) {
        if (only_algo != "all" && only_algo != job.algo) continue;
        double prev_N = 0.0, prev_mean = 0.0;
        for (auto [n, trials] : job.sizes_trials) {
            if (only_n == 0 && n > 512) continue;
            if (only_n > 0 && n != only_n) continue;
            int run_trials = (override_trials > 0) ? override_trials : trials;
            RowSummary r = run_suite_row(job.algo, n, run_trials, prev_N, prev_mean);
            prev_N = static_cast<double>(r.N);
            prev_mean = r.mean_moves;

            std::cout << std::left << std::setw(18) << r.algo
                      << std::setw(5) << r.n
                      << std::setw(9) << r.N
                      << std::setw(4) << r.trials
                      << std::setw(15) << std::fixed << std::setprecision(1) << r.mean_moves
                      << std::setw(11) << std::setprecision(1) << r.se_moves
                      << std::setw(8) << std::setprecision(4) << r.norm_n2
                      << std::setw(8) << std::setprecision(3) << r.loc_exp
                      << std::setw(10) << std::setprecision(3) << r.mean_wall_s
                      << std::setw(8) << std::setprecision(1) << r.m_moves_per_s
                      << "[" << std::setprecision(2)
                      << r.dec[3] << ", " << r.dec[4] << ", " << r.dec[5] << ", " << r.dec[6] << "]"
                      << " (gf=" << r.geom_fails << " res=" << r.rescues << ")" << std::endl;

            csv << r.algo << "," << r.n << "," << r.N << "," << r.trials << ","
                << std::fixed << std::setprecision(2) << r.mean_moves << "," << r.se_moves << ","
                << std::setprecision(6) << r.norm_n2 << "," << std::setprecision(4) << r.loc_exp << ","
                << std::setprecision(4) << r.mean_wall_s << "," << r.se_wall_s << ","
                << std::setprecision(2) << r.m_moves_per_s << ","
                << std::setprecision(2) << r.resets << "," << r.raids << ","
                << r.raid_b << "," << r.avg_U << "," << r.geom_fails << "," << r.rescues;
            for (int k = 0; k < 10; ++k) csv << "," << std::setprecision(4) << r.dec[k];
            csv << "\n";
            csv.flush();
        }
    }
    return 0;
}
