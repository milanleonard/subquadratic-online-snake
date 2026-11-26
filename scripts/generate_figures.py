#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures from results/benchmarks.csv."""

import csv
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "grid.linewidth": 0.6,
    "lines.linewidth": 1.9,
    "lines.markersize": 5.5,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.06,
})

STYLE = {
    "fixed_cycle":      {"label": "Fixed Cycle",                      "color": "#64748b", "ls": ":",  "marker": "s"},
    "cycle_50":         {"label": "Tapsell Cycle + 50% Shortcuts",    "color": "#d97706", "ls": "--", "marker": "^"},
    "cycle_100":        {"label": "Unbounded Cycle Shortcuts (100%)", "color": "#7c3aed", "ls": "-.", "marker": "D"},
    "dhcr_repair":      {"label": "DHCR-style Repair (our impl.)",    "color": "#dc2626", "ls": "--", "marker": "v"},
    "tree_raid_proved": {"label": "Tree-Raid (2-Pass Structural)",    "color": "#0284c7", "ls": "-",  "marker": "o"},
    "tree_raid_tuned":  {"label": "Tree-Raid (Tuned)",                "color": "#059669", "ls": "-",  "marker": "P"},
}


def load_csv(path):
    data = {}
    with open(path, newline="") as f:
        for row in csv.DictReader(f):
            algo = row["algo"]
            entry = {
                "n": int(row["n"]),
                "N": int(row["N"]),
                "trials": int(row["trials"]),
                "mean_moves": float(row["mean_moves"]),
                "se_moves": float(row["se_moves"]),
                "norm_n2": float(row["moves_over_N2"]),
                "loc_exp": float(row["loc_exp"]),
                "mean_wall_s": float(row["mean_wall_s"]),
                "se_wall_s": float(row["se_wall_s"]),
                "m_moves_per_s": float(row["m_moves_per_s"]),
                "resets": float(row["resets"]),
                "raids": float(row["raids"]),
                "raid_b": float(row["raid_b"]),
                "avg_U": float(row["avg_U"]),
                "dec": [float(row[f"d{k}"]) for k in range(10)],
            }
            data.setdefault(algo, []).append(entry)
    for algo in data:
        data[algo].sort(key=lambda r: r["n"])
    return data


def make_scaling_figure(data, out_dir):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), gridspec_kw={"wspace": 0.27})
    order = ["fixed_cycle", "cycle_50", "cycle_100", "dhcr_repair", "tree_raid_proved", "tree_raid_tuned"]

    # Panel A: Normalized Moves / N^2 vs n (log-2 x axis)
    for algo in order:
        if algo not in data:
            continue
        rows = [r for r in data[algo] if r["n"] >= 32]
        ns = np.array([r["n"] for r in rows])
        ys = np.array([r["norm_n2"] for r in rows])
        se = np.array([r["se_moves"] / (r["N"] ** 2) for r in rows])
        st = STYLE[algo]
        ax1.errorbar(ns, ys, yerr=se, label=st["label"], color=st["color"],
                     linestyle=st["ls"], marker=st["marker"], capsize=2.5,
                     linewidth=2.1 if "tree_raid" in algo else 1.6,
                     markersize=6.0 if "tree_raid" in algo else 4.8)

    ax1.set_xscale("log", base=2)
    ax1.set_xticks([32, 64, 128, 256, 512])
    ax1.set_xticklabels(["32\n(1k)", "64\n(4k)", "128\n(16k)", "256\n(65.5k)", "512\n(262k)"])
    ax1.set_xlim(27, 670)
    ax1.set_ylim(0.04, 0.285)
    ax1.set_xlabel(r"Board side $n$ (cells $N = n^2$)")
    ax1.set_ylabel(r"Normalized mean moves $M(N) / N^2$")
    ax1.set_title(r"(a) Quadratic Plateau vs. Sub-Quadratic Decay")

    for algo, dy in [("fixed_cycle", 0.005), ("cycle_50", 0.004), ("cycle_100", -0.011),
                     ("tree_raid_proved", 0.004), ("tree_raid_tuned", -0.009)]:
        if algo in data and data[algo][-1]["n"] == 512:
            val = data[algo][-1]["norm_n2"]
            ax1.annotate(f"{val:.3f}", xy=(512, val), xytext=(545, val + dy),
                         fontsize=8.0, fontweight="bold" if "tree_raid" in algo else "normal",
                         color=STYLE[algo]["color"], va="center")

    # Panel B: Local Scaling Exponent across doublings
    pair_labels = [r"$32{\to}64$", r"$64{\to}128$", r"$128{\to}256$", r"$256{\to}512$"]
    pair_map = {64: 0, 128: 1, 256: 2, 512: 3}

    ax2.axhline(2.0, color="#94a3b8", lw=1.0, ls=":", zorder=1)
    ax2.axhline(1.75, color="#0284c7", lw=1.0, ls="--", alpha=0.70, zorder=1)
    ax2.axhline(5.0 / 3.0, color="#64748b", lw=0.95, ls="-.", alpha=0.70, zorder=1)
    ax2.text(3.12, 1.744, r"$\frac{7}{4}=1.75$", fontsize=8.4, color="#0284c7", va="top", ha="left")
    ax2.text(3.12, 5.0 / 3.0 - 0.005, r"$\frac{5}{3}\approx 1.67$", fontsize=8.4, color="#475569", va="top", ha="left")

    for algo in order:
        if algo not in data:
            continue
        xs, ys = [], []
        for r in data[algo]:
            if r["n"] in pair_map and r["loc_exp"] > 0:
                xs.append(pair_map[r["n"]])
                ys.append(r["loc_exp"])
        if not xs:
            continue
        st = STYLE[algo]
        ax2.plot(xs, ys, label=st["label"], color=st["color"], linestyle=st["ls"],
                 marker=st["marker"], linewidth=2.1 if "tree_raid" in algo else 1.5,
                 markersize=6.0 if "tree_raid" in algo else 4.6)

    ax2.set_xticks([0, 1, 2, 3])
    ax2.set_xticklabels(pair_labels)
    ax2.set_xlim(-0.25, 3.72)
    ax2.set_ylim(1.60, 2.07)
    ax2.set_xlabel(r"Consecutive board doubling $n_1 \to n_2$")
    ax2.set_ylabel(r"Local exponent $\hat{a} = \log(M_2/M_1)/\log(N_2/N_1)$")
    ax2.set_title(r"(b) Empirical Local Scaling Exponent")

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.09),
               ncol=3, frameon=True, fancybox=True, framealpha=0.95, edgecolor="#cbd5e1")

    fig.savefig(os.path.join(out_dir, "fig_scaling_main.pdf"))
    plt.close(fig)


def make_deciles_runtime_figure(data, out_dir):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.95), gridspec_kw={"wspace": 0.28})
    order = ["fixed_cycle", "cycle_50", "cycle_100", "dhcr_repair", "tree_raid_proved", "tree_raid_tuned"]

    # Panel A: All 10 fill deciles at n = 512 (moves/apple in units of n)
    dec_x = np.arange(10) * 10 + 5
    zorder_map = {"fixed_cycle": 2, "cycle_100": 3, "cycle_50": 5, "tree_raid_proved": 4, "tree_raid_tuned": 6}
    for algo in ["fixed_cycle", "cycle_100", "cycle_50", "tree_raid_proved", "tree_raid_tuned"]:
        if algo not in data:
            continue
        rows512 = [r for r in data[algo] if r["n"] == 512]
        if not rows512:
            continue
        st = STYLE[algo]
        ax1.plot(dec_x, rows512[0]["dec"], label=st["label"], color=st["color"],
                 linestyle=st["ls"], marker=st["marker"], zorder=zorder_map[algo],
                 linewidth=2.2 if "tree_raid" in algo else (1.9 if algo == "cycle_50" else 1.6),
                 markersize=5.6 if "tree_raid" in algo else 4.6)

    ax1.axvspan(30, 70, color="#059669", alpha=0.075, zorder=1)
    ax1.text(50, 244, "Mid-game (30–70% fill)", fontsize=7.8, color="#047857",
             ha="center", va="top", fontweight="bold")
    ax1.set_xticks(np.arange(0, 101, 20))
    ax1.set_xlabel("Board fill percentage (%)")
    ax1.set_ylabel(r"Mean moves / apple (in units of $n = 512$)")
    ax1.set_title(r"(a) Per-Decile Cost Profile at $n = 512$ ($N = 262{,}144$)")
    ax1.set_xlim(0, 100)
    ax1.set_ylim(0, 260)

    # Panel B: Wall-clock runtime relative to Tapsell Cycle+50% (n = 64..512) with +-1 SE error bars
    # and direct Xeon Gold 6154 single-game wall-time callouts (s) at each curve's max tested n.
    ref_wall = {r["n"]: (r["mean_wall_s"], r["se_wall_s"]) for r in data["cycle_50"]}
    ax2.axhline(1.0, color="#d97706", lw=1.0, ls="--", alpha=0.45, zorder=1)

    for algo in order:
        if algo not in data:
            continue
        rows = [r for r in data[algo] if r["n"] >= 64 and r["n"] in ref_wall]
        ns = np.array([r["n"] for r in rows])
        ratios = np.array([r["mean_wall_s"] / ref_wall[r["n"]][0] for r in rows])
        # Propagate relative SE of algorithm runtime (plus reference SE for non-reference curves)
        rel_se = []
        for r, rat in zip(rows, ratios):
            rw, rse = ref_wall[r["n"]]
            if algo == "cycle_50":
                rel_se.append(rse / rw)
            else:
                rel_se.append(rat * np.hypot(r["se_wall_s"] / r["mean_wall_s"], rse / rw))
        st = STYLE[algo]
        ax2.errorbar(ns, ratios, yerr=rel_se, label=st["label"], color=st["color"],
                     linestyle=st["ls"], marker=st["marker"], capsize=2.6,
                     linewidth=2.1 if "tree_raid" in algo else 1.6,
                     markersize=5.8 if "tree_raid" in algo else 4.7)

    ax2.set_xscale("log", base=2)
    ax2.set_yscale("log")
    ax2.set_xticks([64, 128, 256, 512])
    ax2.set_xticklabels(["64\n(4k)", "128\n(16k)", "256\n(65.5k)", "512\n(262k)"])
    ax2.set_yticks([0.75, 1.0, 1.5, 2.0, 4.0, 8.0])
    ax2.set_yticklabels(["0.75×", "1.0×", "1.5×", "2.0×", "4.0×", "8.0×"])
    ax2.set_xlim(54, 780)
    ax2.set_ylim(0.70, 10.5)
    ax2.set_xlabel(r"Board side $n$ (cells $N = n^2$)")
    ax2.set_ylabel("Wall time relative to Tapsell Cycle+50%")
    ax2.set_title("(b) Relative Wall-Clock Runtime (Xeon Gold 6154)")

    # Direct single-game wall-clock time callouts (formatted dynamically from CSV)
    callouts = {
        "dhcr_repair":      (256, 256 * 1.18, 1.12, "{w:.1f}s @ 256"),
        "fixed_cycle":      (512, 548,        1.14, "{w:.0f}s"),
        "cycle_100":        (512, 548,        0.88, "{w:.0f}s"),
        "tree_raid_proved": (512, 548,        1.00, "{w:.0f}s"),
        "cycle_50":         (512, 548,        1.09, "{w:.0f}s"),
        "tree_raid_tuned":  (512, 548,        0.86, "{w:.0f}s"),
    }
    for algo, (target_n, x_txt, y_mult, fmt) in callouts.items():
        if algo not in data or target_n not in ref_wall:
            continue
        match = [r for r in data[algo] if r["n"] == target_n]
        if not match:
            continue
        w = match[0]["mean_wall_s"]
        rat = w / ref_wall[target_n][0]
        ax2.annotate(fmt.format(w=w), xy=(target_n, rat), xytext=(x_txt, rat * y_mult),
                     fontsize=7.9, fontweight="bold" if "tree_raid" in algo else "normal",
                     color=STYLE[algo]["color"], va="center",
                     arrowprops=dict(arrowstyle="-", color=STYLE[algo]["color"], lw=0.6, alpha=0.6))

    handles, labels = ax2.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.09),
               ncol=3, frameon=True, fancybox=True, framealpha=0.95, edgecolor="#cbd5e1")

    fig.savefig(os.path.join(out_dir, "fig_deciles_runtime.pdf"))
    plt.close(fig)


def make_midgame_scaling_figure(data, out_dir):
    fig, ax = plt.subplots(figsize=(5.8, 3.65))
    for algo in ["fixed_cycle", "cycle_50", "cycle_100", "tree_raid_proved", "tree_raid_tuned"]:
        if algo not in data:
            continue
        rows = [r for r in data[algo] if r["n"] >= 32]
        ns = np.array([r["n"] for r in rows])
        mid = np.array([0.5 * (r["dec"][4] + r["dec"][5]) for r in rows])
        st = STYLE[algo]
        ax.plot(ns, mid, label=st["label"], color=st["color"], linestyle=st["ls"],
                marker=st["marker"], linewidth=2.1 if "tree_raid" in algo else 1.6)
        if rows[-1]["n"] == 512:
            if algo == "fixed_cycle":
                ax.annotate(f"{mid[-1]:.0f}$n$ (Fixed/Unb.)", xy=(512, mid[-1]),
                            xytext=(548, mid[-1] * 1.09), fontsize=7.9, color="#475569", va="center")
            elif algo == "cycle_50":
                ax.annotate(f"{mid[-1]:.1f}$n$", xy=(512, mid[-1]),
                            xytext=(548, mid[-1] * 0.89), fontsize=7.9, color=st["color"], va="center")
            elif algo != "cycle_100":
                ax.annotate(f"{mid[-1]:.1f}$n$", xy=(512, mid[-1]), xytext=(548, mid[-1]),
                            fontsize=8.1, color=st["color"], va="center", fontweight="bold")

    ns_ref = np.array([32.0, 512.0])
    ax.plot(ns_ref, 0.25 * ns_ref, color="#94a3b8", ls=":", lw=0.9)
    ax.plot(ns_ref, 1.55 * np.sqrt(ns_ref), color="#059669", ls=":", lw=1.0, alpha=0.65)
    ax.text(230, 17.5, r"slope $\frac{1}{2}$ ($O(N^{7/4})$)", fontsize=8.2, color="#059669", rotation=18)

    ax.set_xscale("log", base=2)
    ax.set_yscale("log", base=2)
    ax.set_xticks([32, 64, 128, 256, 512])
    ax.set_xticklabels(["32", "64", "128", "256", "512"])
    ax.set_yticks([8, 16, 32, 64, 128])
    ax.set_yticklabels(["$8n$", "$16n$", "$32n$", "$64n$", "$128n$"])
    ax.set_xlim(28, 1120)
    ax.set_ylim(5.5, 195)
    ax.set_xlabel(r"Board side $n$")
    ax.set_ylabel(r"Mid-game (40–60%) moves/apple (units of $n$)")
    ax.set_title(r"Mid-Game (40–60% Fill) Scaling: $\Theta(N^2)$ vs. $O(N^{7/4})$")
    ax.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cbd5e1")

    fig.savefig(os.path.join(out_dir, "fig_midgame_scaling.pdf"))
    plt.close(fig)


def main():
    csv_path = sys.argv[1] if len(sys.argv) > 1 else "results/benchmarks.csv"
    out_dir = sys.argv[2] if len(sys.argv) > 2 else "paper/figures"
    os.makedirs(out_dir, exist_ok=True)
    data = load_csv(csv_path)
    make_scaling_figure(data, out_dir)
    make_deciles_runtime_figure(data, out_dir)
    make_midgame_scaling_figure(data, out_dir)
    print(f"Generated figures in {out_dir}")


if __name__ == "__main__":
    main()
