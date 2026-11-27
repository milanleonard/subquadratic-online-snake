# Breaking the Quadratic Barrier in Online Snake

**Author:** Milan Leonard *(with AI research assistance from Google Gemini; see Acknowledgments)*

Companion code, benchmarks, LaTeX manuscript, and Lean 4 formalization for:
> *Breaking the Quadratic Barrier in Online Snake: An $O(N^{7/4})$ Guaranteed-Win Algorithm, Structural Barriers, and Lower Bounds*

## Overview

On an even $n \times n$ grid ($N = n^2$ cells), online Snake advances the head one orthogonal cell per discrete **step** (distinct from a player's direction-change turn). Standard guaranteed-win strategies require $\Theta(N^2)$ expected steps. This repository provides the instrumental code, Lean 4 formalization, NUMA-pinned benchmark data up to $n = 1024$ ($1{,}048{,}576$ cells), and arXiv-ready LaTeX source for the first provably sub-quadratic guaranteed-win strategy:

1. **Exact-Rules C++20 Benchmark & Test Suite (`src/`):** Apples-to-apples implementations of six guaranteed-win strategies sharing an exact-rules simulator (`UltraSnakeGame` / `SnakeGame`) with unbiased Lemire uniform rejection sampling and per-step collision assertions:
   - `fixed_cycle` — Static comb Hamiltonian cycle ($0.2500\,N^2$, $\hat{a} = 2.000$; $243.5\,\text{min/game}$ at $n = 1024$)
   - `cycle_50` — Tapsell's perturbed Hamiltonian cycle with greedy safe shortcuts below $50\%$ fill ($0.1249\,N^2$, $\hat{a} = 2.000$; $108.0\,\text{min/game}$ at $n = 1024$)
   - `cycle_100` — Unbounded cycle-shortcut ablation ($100\%$ cutoff; $0.2493\,N^2$ at $n = 512$)
   - `dhcr_repair` — Our DHCR-style dynamic spanning-tree / BFS repair implementation ($O(N)$/apple CPU; $0.1864\,N^2$ at $n = 256$)
   - `tree_raid_proved` — **Tree-Raid (2-Pass Structural)**: instantiates every structural mechanism of **Theorem 3.5** (warm-up, dynamic $K(\ell_0, f_0)$, $0.90\,\ell_0$ epoch length cap, $2$-pass flush, and $O(1)$ deterministic $T_{\mathrm{rescue}}$ guard) with practical finite-$n$ constants ($0.0786\,N^2$, $\hat{a} = 1.758$ at $n = 1024$; $108.9\,\text{min/game}$, $2.24\times$ faster than Fixed Cycle and wall-clock parity with Tapsell Cycle+$50\%$)
   - `tree_raid_tuned` — **Tree-Raid (Tuned)**: practical $1$-pass variant retaining valley-hanging tree raids, launch-block locking, and the $O(1)$ $T_{\mathrm{rescue}}$ guard ($0.0518\,N^2$, $\hat{a} = 1.744$ at $n = 1024$; $4{,}437.6 \pm 33.8\,\text{s/game} \approx 74.0\,\text{min/game}$ on Xeon Gold 6154, beating Fixed Cycle by **$3.29\times$** in wall time / $4.82\times$ in steps, and beating Tapsell Cycle+$50\%$ by **$1.46\times$** in wall time / $2.41\times$ in steps, $t = 30.35$)
2. **Lean 4 Safety Kernel & Deterministic Bounds (`lean/`):** Zero-`sorry`, zero-custom-axiom Lean 4 (`v4.16.0`, Mathlib4 in `Bounds.lean`) formalization (`6,548` lines across five modules) verifying complement connectivity, inductive $4k$-step tree cycles, raid-detour splicing, the concrete fixed master layout (`GridMaster`), cyclic-order monotonicity / mixed-schedule flush evacuation, the end-to-end composed $T_{\mathrm{rescue}}$ + Manhattan-1 core-bridge graft theorem (`pass1_rescue_and_core_graft`), and the key deterministic geometric/analytic bounds of Sections 3 and 5 (`Bounds.lean`: Chebyshev-$k$ envelope rib-convexity & $(4/3)k^3$ count, upward-step dilation injection, $T_{\mathrm{rescue}}$ exponential tail, exact $L_1$-ball cardinality & eighth-board bound, and concentric-shell $9$-cover double counting).
3. **Manuscript & Reproducible Vector Figures (`paper/`, `scripts/`):** Compact arXiv-format LaTeX manuscript ([`paper/main.tex`](paper/main.tex) $\to$ [`paper/main.pdf`](paper/main.pdf)), TikZ architectural, barrier, and lower-bound diagrams, and reproducible vector PDF charts generated directly from [`results/benchmarks.csv`](results/benchmarks.csv).

## Repository Layout

```text
.
├── src/
│   ├── snake_core.hpp        # Exact-rules simulator (SnakeGame & UltraSnakeGame)
│   ├── strategies.hpp        # All 6 guaranteed-win strategies (including O(1) T_rescue)
│   ├── run_benchmarks.cpp    # Parallel OpenMP benchmark runner (supports optional n & trials)
│   └── test_suite.cpp        # Stress suite (n=12..64) + adversarial T_rescue trigger test
├── lean/
│   ├── lean-toolchain        # leanprover/lean4:v4.16.0
│   ├── lakefile.toml         # Lake configuration (Mathlib4 v4.16.0 for Bounds.lean)
│   ├── lake-manifest.json    # Pinned Mathlib4 v4.16.0 manifest
│   ├── SnakeProof.lean       # Root module
│   └── SnakeProof/
│       ├── Basic.lean        # Abstract graphs, trees, cycles, complement connectivity
│       ├── TreeCycle.lean    # Inductive 4k-step tree cycles & raid-detour splicing
│       ├── GridMaster.lean   # Concrete m x m MasterLayout, C_0, and full C(T_master)
│       ├── Rescue.lean       # Cyclic monotonicity, flush evacuation, T_rescue & core graft
│       └── Bounds.lean       # Mathlib4-backed Chebyshev envelope, dilation, tail, L1 & shell bounds
├── scripts/
│   └── generate_figures.py   # Reproducible vector PDF plots from results/benchmarks.csv
├── results/
│   └── benchmarks.csv        # Published NUMA-pinned Xeon Gold 6154 dataset (n=32..1024)
├── paper/
│   ├── main.tex              # LaTeX manuscript (concise main paper + appendices)
│   ├── main.pdf              # Compiled PDF
│   ├── references.bib        # BibTeX bibliography
│   └── figures/              # TikZ diagrams (.tex) + vector PDF charts (.pdf)
├── Makefile
├── requirements.txt
├── LICENSE
└── README.md
```

## Quick Reproduction

```bash
# 1. Build and run the fast correctness + adversarial T_rescue test suite (~2s)
make test

# 2. Run a fresh benchmark suite (writes to results/benchmarks_run.csv by default;
#    published dataset is preserved in results/benchmarks.csv)
make build
numactl --cpunodebind=0 --membind=0 taskset -c 0-7 env OMP_PROC_BIND=true OMP_PLACES=cores \
  ./run_benchmarks results/benchmarks_run.csv all
# Optional single-size n=1024 run (e.g., 8 trials of tree_raid_tuned):
# ./run_benchmarks results/bench_1024.csv tree_raid_tuned 1024 8

# 3. Regenerate all vector figures and compile the PDF (requires TeX Live + requirements.txt)
make pdf

# 4. Verify the Lean 4 formalization (requires Lean 4 v4.16.0 via elan)
cd lean && lake exe cache get && lake build
```

## Acknowledgments and AI Disclosure

Consistent with arXiv policy on generative AI tools, this project benefited from substantial research assistance from Google Gemini (algorithm exploration, proof development, C++20 implementation, Lean 4 formalization, and manuscript drafting), as well as adversarial correctness and exposition review with Google Gemini and Anthropic Claude. The author directed the work, verified all proofs and code, and assumes full responsibility for the repository and paper.
