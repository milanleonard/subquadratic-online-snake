# Breaking the Quadratic Barrier in Online Snake

**Author:** Milan Leonard *(with AI research assistance from Google Gemini; see Acknowledgments)*

Companion code, benchmarks, LaTeX manuscript, and Lean 4 combinatorial safety kernel for:
> *Breaking the Quadratic Barrier in Online Snake: An $O(N^{7/4})$ Guaranteed-Win Algorithm, Structural Barriers, and Lower Bounds*

## Overview

Standard guaranteed-win online Snake strategies on an even $n \times n$ grid ($N = n^2$ cells) exhibit $\Theta(N^2)$ expected moves. This repository provides the instrumental code, machine-verified combinatorial safety kernel, benchmark data, and publication-ready LaTeX source for the first provably sub-quadratic guaranteed-win strategy:

1. **Exact-Rules C++20 Benchmark & Test Suite (`src/`):** Apples-to-apples implementations of six guaranteed-win strategies sharing an exact-rules simulator (`UltraSnakeGame` / `SnakeGame`) with unbiased Lemire uniform rejection sampling and per-move collision assertions:
   - `fixed_cycle` — Static comb Hamiltonian cycle ($\approx 0.250\,N^2$)
   - `cycle_50` — Tapsell's perturbed Hamiltonian cycle with greedy safe shortcuts below $50\%$ fill ($\approx 0.125\,N^2$)
   - `cycle_100` — Unbounded cycle-shortcut ablation ($100\%$ cutoff; $\approx 0.249\,N^2$)
   - `dhcr_repair` — Our DHCR-style dynamic spanning-tree / BFS repair implementation ($O(N)$/apple CPU; $\approx 0.186\,N^2$ at $n = 256$)
   - `tree_raid_proved` — **Tree-Raid (2-Pass Structural)**: instantiates every structural mechanism of **Theorem 3.5** (warm-up, dynamic $K(\ell_0, f_0)$, $0.90\,\ell_0$ epoch length cap, $2$-pass flush, and $O(1)$ deterministic $T_{\mathrm{rescue}}$ guard) with practical finite-$n$ constants ($0.1100\,N^2$, $\hat{a} = 1.782$ at $n = 512$)
   - `tree_raid_tuned` — **Tree-Raid (Tuned)**: practical $1$-pass variant retaining valley-hanging tree raids, launch-block locking, and the $O(1)$ $T_{\mathrm{rescue}}$ guard ($0.0739\,N^2$, $\hat{a} = 1.762$ at $n = 512$; $130.4 \pm 1.5\,\text{s/game}$ on Xeon Gold 6154, beating Fixed Cycle by $2.25\times$, Unbounded Shortcuts by $2.21\times$, our DHCR-style implementation by $5.68\times$ at $n = 256$, and reaching wall-clock parity/crossover with Tapsell Cycle+$50\%$ at $n = 512$)
2. **Standalone Lean 4 Combinatorial Safety Kernel (`lean/`):** Zero-Mathlib, zero-`sorry`, zero-custom-axiom Lean 4 (`v4.16.0`) formalization (`5,133` lines across four modules) verifying complement connectivity, inductive $4k$-step tree cycles, raid-detour splicing, the concrete fixed master layout (`GridMaster`), cyclic-order monotonicity / mixed-schedule flush evacuation, and the end-to-end composed $T_{\mathrm{rescue}}$ + Manhattan-1 core-bridge graft theorem (`pass1_rescue_and_core_graft`).
3. **Manuscript & Reproducible Vector Figures (`paper/`, `scripts/`):** Compact arXiv-format LaTeX manuscript ([`paper/main.tex`](paper/main.tex) $\to$ [`paper/main.pdf`](paper/main.pdf)), TikZ architectural, barrier, and lower-bound diagrams, and reproducible vector PDF charts generated directly from [`results/benchmarks.csv`](results/benchmarks.csv).

## Repository Layout

```text
.
├── src/
│   ├── snake_core.hpp        # Exact-rules simulator (SnakeGame & UltraSnakeGame)
│   ├── strategies.hpp        # All 6 guaranteed-win strategies (including O(1) T_rescue)
│   ├── run_benchmarks.cpp    # Parallel OpenMP benchmark runner (8-thread unified suite)
│   └── test_suite.cpp        # Stress suite (n=12..64) + adversarial T_rescue trigger test
├── lean/
│   ├── lean-toolchain        # leanprover/lean4:v4.16.0
│   ├── lakefile.toml         # Zero-Mathlib Lake configuration
│   ├── SnakeProof.lean       # Root module
│   └── SnakeProof/
│       ├── Basic.lean        # Abstract graphs, trees, cycles, complement connectivity
│       ├── TreeCycle.lean    # Inductive 4k-step tree cycles & raid-detour splicing
│       ├── GridMaster.lean   # Concrete m x m MasterLayout, C_0, and full C(T_master)
│       └── Rescue.lean       # Cyclic monotonicity, flush evacuation, T_rescue & core graft
├── scripts/
│   └── generate_figures.py   # Reproducible vector PDF plots from results/benchmarks.csv
├── results/
│   └── benchmarks.csv        # Published NUMA-pinned Xeon Gold 6154 benchmark dataset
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
taskset -c 0-7 env OMP_PROC_BIND=true OMP_PLACES=cores ./run_benchmarks results/benchmarks_run.csv all

# 3. Regenerate all vector figures and compile the PDF (requires TeX Live + requirements.txt)
make pdf

# 4. Verify the Lean 4 combinatorial safety kernel (requires Lean 4 v4.16.0 via elan)
make lean
```

## Acknowledgments and AI Disclosure

Consistent with arXiv policy on generative AI tools, this project benefited from substantial research assistance from Google Gemini (algorithm exploration, proof development, C++20 implementation, Lean 4 formalization, and manuscript drafting), as well as adversarial correctness and exposition review with Google Gemini and Anthropic Claude. The author directed the work, verified all proofs and code, and assumes full responsibility for the repository and paper.
