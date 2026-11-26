#pragma once

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

// Directions: 0=North(-1,0), 1=East(0,+1), 2=South(+1,0), 3=West(0,-1)
static constexpr int DR[4] = {-1, 0, 1, 0};
static constexpr int DC[4] = {0, 1, 0, -1};

// Unbiased uniform integer in [0, bound) using Lemire's rejection method (exact for all bound >= 1).
inline uint64_t uniform_u64(std::mt19937_64& rng, uint64_t bound) {
    if ((bound & (bound - 1)) == 0) return rng() & (bound - 1);
    uint64_t threshold = (-bound) % bound;
    while (true) {
        uint64_t r = rng();
        if (r >= threshold) return r % bound;
    }
}

struct DSU {
    std::vector<int> p, sz;
    DSU() = default;
    explicit DSU(int n) : p(n), sz(n, 1) { std::iota(p.begin(), p.end(), 0); }
    void reset(int n) {
        p.resize(n);
        sz.assign(n, 1);
        std::iota(p.begin(), p.end(), 0);
    }
    int find(int x) {
        while (p[x] != x) {
            p[x] = p[p[x]];
            x = p[x];
        }
        return x;
    }
    bool unite(int a, int b) {
        a = find(a);
        b = find(b);
        if (a == b) return false;
        if (sz[a] < sz[b]) std::swap(a, b);
        p[b] = a;
        sz[a] += sz[b];
        return true;
    }
};

// Exact rules simulator on an n x n grid (even n = 2m), with O(1) move/apple
// updates and built-in 2x2 block spanning-tree decision tracking.
struct SnakeGame {
    int n;  // board side (even)
    int m;  // block grid side = n / 2
    int N;  // n * n
    int M;  // m * m

    // Edges of the m x m block grid:
    // Horizontal edges (between (R, C) and (R, C+1)): id = R * (m - 1) + C, count = m * (m - 1)
    // Vertical edges (between (R, C) and (R+1, C)):   id = h_edges + R * m + C, count = (m - 1) * m
    int h_edges;
    int num_edges;

    // Snake state
    std::vector<int> ring;       // circular buffer of cell indices, size N
    std::vector<int> ring_edge;  // edge decided when stepping FROM ring[i], -1 if border/none
    std::vector<int8_t> ring_is_cross; // 1 if cross, 0 if turn
    int head_idx = 0;            // index of head in ring
    int tail_idx = 0;            // index of tail in ring
    int len = 1;                 // current snake length (1..N)
    int apple = -1;              // current apple cell
    int64_t moves = 0;

    // Occupancy & O(1) uniform free-cell sampling
    std::vector<uint8_t> occ;       // 1 if cell is in snake body
    std::vector<int> free_cells;    // packed list of free cells
    std::vector<int> free_pos;      // cell -> index in free_cells (-1 if occupied)
    std::vector<uint8_t> block_occ; // 0..4 occupied cells in each block

    // Spanning-tree edge decisions from body cells [tail .. head-1]
    std::vector<uint8_t> cross_cnt; // 0..2
    std::vector<uint8_t> turn_cnt;  // 0..2

    // Metrics
    int64_t decile_moves[10] = {0};
    int64_t decile_apples[10] = {0};
    int64_t moves_at_last_apple = 0;

    // Precomputed O(1) cell transition tables (zero integer division in hot loops!)
    std::vector<int> tbl_blk;        // cell -> block_id
    std::vector<int> tbl_turn;       // cell -> next_turn_cell
    std::vector<int> tbl_cross;      // cell -> next_cross_cell (-1 if border)
    std::vector<int> tbl_cross_blk;  // cell -> block_id of next_cross_cell (-1 if border)
    std::vector<int> tbl_edge;       // cell -> controlled edge (-1 if border)

    std::mt19937_64 rng;

    SnakeGame(int n_, uint64_t seed)
        : n(n_), m(n_ / 2), N(n_ * n_), M((n_ / 2) * (n_ / 2)),
          h_edges((n_ / 2) * (n_ / 2 - 1)),
          num_edges(2 * (n_ / 2) * (n_ / 2 - 1)),
          ring(N), ring_edge(N, -1), ring_is_cross(N, 0),
          occ(N, 0), free_cells(N), free_pos(N), block_occ(M, 0),
          cross_cnt(num_edges, 0), turn_cnt(num_edges, 0),
          tbl_blk(N), tbl_turn(N), tbl_cross(N), tbl_cross_blk(N, -1), tbl_edge(N),
          rng(seed) {
        assert(n >= 2 && (n % 2 == 0));
        for (int i = 0; i < N; ++i) {
            free_cells[i] = i;
            free_pos[i] = i;
            tbl_blk[i] = cell_block(i);
            tbl_turn[i] = next_turn_cell(i);
            tbl_cross[i] = next_cross_cell(i);
            tbl_cross_blk[i] = (tbl_cross[i] >= 0) ? cell_block(tbl_cross[i]) : -1;
            tbl_edge[i] = cell_controlled_edge(i);
        }
        int start = static_cast<int>(uniform_u64(rng, static_cast<uint64_t>(N)));
        ring[0] = start;
        head_idx = 0;
        tail_idx = 0;
        len = 1;
        occupy_cell(start);
        place_apple();
    }

    inline int cell_id(int r, int c) const { return r * n + c; }
    inline int cell_block(int cell) const {
        int r = cell / n, c = cell % n;
        return (r >> 1) * m + (c >> 1);
    }
    // Quadrant inside 2x2 block: 0=TL, 1=TR, 2=BR, 3=BL
    inline int cell_quad(int cell) const {
        int r = cell / n, c = cell % n;
        int rr = r & 1, cc = c & 1;
        if (rr == 0 && cc == 0) return 0; // TL
        if (rr == 0 && cc == 1) return 1; // TR
        if (rr == 1 && cc == 1) return 2; // BR
        return 3;                         // BL
    }

    inline int edge_h(int R, int C) const { return R * (m - 1) + C; }
    inline int edge_v(int R, int C) const { return h_edges + R * m + C; }

    // Returns block edge controlled by cell (or -1 if border)
    inline int cell_controlled_edge(int cell) const {
        int r = cell / n, c = cell % n;
        int R = r >> 1, C = c >> 1;
        int q = cell_quad(cell);
        if (q == 0) return (R > 0) ? edge_v(R - 1, C) : -1;
        if (q == 1) return (C + 1 < m) ? edge_h(R, C) : -1;
        if (q == 2) return (R + 1 < m) ? edge_v(R, C) : -1;
        return (C > 0) ? edge_h(R, C - 1) : -1;
    }

    // Returns the two legal block-tree next cells from `cell`:
    // cross_cell = -1 if border.
    inline int next_turn_cell(int cell) const {
        int r = cell / n, c = cell % n;
        int q = cell_quad(cell);
        // TL->TR(E), TR->BR(S), BR->BL(W), BL->TL(N)
        static constexpr int TURN_DR[4] = {0, 1, 0, -1};
        static constexpr int TURN_DC[4] = {1, 0, -1, 0};
        return cell_id(r + TURN_DR[q], c + TURN_DC[q]);
    }

    inline int next_cross_cell(int cell) const {
        int r = cell / n, c = cell % n;
        int q = cell_quad(cell);
        // TL->N, TR->E, BR->S, BL->W
        int nr = r + DR[q], nc = c + DC[q];
        if (nr < 0 || nr >= n || nc < 0 || nc >= n) return -1;
        return cell_id(nr, nc);
    }

    inline int head() const { return ring[head_idx]; }
    inline int tail() const { return ring[tail_idx]; }
    inline bool won() const { return len == N; }

    inline void occupy_cell(int cell) {
        assert(!occ[cell]);
        occ[cell] = 1;
        block_occ[cell_block(cell)]++;
        int pos = free_pos[cell];
        assert(pos >= 0);
        int last = free_cells.back();
        free_cells[pos] = last;
        free_pos[last] = pos;
        free_cells.pop_back();
        free_pos[cell] = -1;
    }

    inline void vacate_cell(int cell) {
        assert(occ[cell]);
        occ[cell] = 0;
        block_occ[cell_block(cell)]--;
        free_pos[cell] = static_cast<int>(free_cells.size());
        free_cells.push_back(cell);
    }

    inline void place_apple() {
        if (free_cells.empty()) {
            apple = -1;
            return;
        }
        size_t idx = static_cast<size_t>(uniform_u64(rng, free_cells.size()));
        apple = free_cells[idx];
    }

    // Execute a single move to adjacent cell `nxt`. Throws on illegal move.
    // Returns true if apple was eaten.
    inline bool step(int nxt) {
        int h = head();
        int hr = h / n, hc = h % n;
        int nr = nxt / n, nc = nxt % n;
        if (nxt < 0 || nxt >= N || std::abs(hr - nr) + std::abs(hc - nc) != 1) {
            throw std::runtime_error("Illegal non-adjacent move!");
        }

        // Record block-tree decision if this is a turn or cross move
        int e = cell_controlled_edge(h);
        int t_cell = next_turn_cell(h);
        int c_cell = next_cross_cell(h);
        if (nxt == c_cell && e >= 0) {
            ring_edge[head_idx] = e;
            ring_is_cross[head_idx] = 1;
            cross_cnt[e]++;
        } else if (nxt == t_cell && e >= 0) {
            ring_edge[head_idx] = e;
            ring_is_cross[head_idx] = 0;
            turn_cnt[e]++;
        } else {
            ring_edge[head_idx] = -1;
            ring_is_cross[head_idx] = 0;
        }

        bool ate = (nxt == apple);
        if (!ate) {
            // Vacate tail first (head may step into vacated tail cell)
            int te = ring_edge[tail_idx];
            if (te >= 0) {
                if (ring_is_cross[tail_idx]) cross_cnt[te]--;
                else turn_cnt[te]--;
            }
            vacate_cell(ring[tail_idx]);
            tail_idx = (tail_idx + 1 == N) ? 0 : tail_idx + 1;
        }

        if (occ[nxt]) {
            throw std::runtime_error("Collision with own body!");
        }

        head_idx = (head_idx + 1 == N) ? 0 : head_idx + 1;
        ring[head_idx] = nxt;
        occupy_cell(nxt);
        moves++;

        if (ate) {
            // Record decile based on fill fraction BEFORE eating (length `len`)
            int dec = static_cast<int>((static_cast<int64_t>(len) * 10) / N);
            if (dec > 9) dec = 9;
            decile_moves[dec] += (moves - moves_at_last_apple);
            decile_apples[dec] += 1;
            moves_at_last_apple = moves;
            len++;
            place_apple();
        }
        return ate;
    }

    // Build a spanning tree compatible with all current binding body decisions,
    // preferring edges in `preferred` (which may be empty).
    // Returns false iff current state is NOT tree-completable (should never happen!).
    bool build_compatible_tree(std::vector<uint8_t>& out_tree,
                               const std::vector<uint8_t>& preferred,
                               DSU& dsu) const {
        out_tree.assign(num_edges, 0);
        dsu.reset(M);
        int added = 0;

        // Pass 0: forced crossed edges (must be acyclic and disjoint from turned edges)
        for (int e = 0; e < num_edges; ++e) {
            if (cross_cnt[e] > 0) {
                if (turn_cnt[e] > 0) return false;
                auto [u, v] = edge_endpoints(e);
                if (!dsu.unite(u, v)) return false; // cycle in forced edges!
                out_tree[e] = 1;
                added++;
            }
        }

        // Pass 1: preferred allowed edges
        if (!preferred.empty()) {
            for (int e = 0; e < num_edges; ++e) {
                if (preferred[e] && cross_cnt[e] == 0 && turn_cnt[e] == 0) {
                    auto [u, v] = edge_endpoints(e);
                    if (dsu.unite(u, v)) {
                        out_tree[e] = 1;
                        added++;
                    }
                }
            }
        }

        // Pass 2: any remaining allowed edges
        for (int e = 0; e < num_edges; ++e) {
            if (cross_cnt[e] == 0 && turn_cnt[e] == 0) {
                auto [u, v] = edge_endpoints(e);
                if (dsu.unite(u, v)) {
                    out_tree[e] = 1;
                    added++;
                }
            }
        }

        return added == M - 1;
    }

    inline std::pair<int, int> edge_endpoints(int e) const {
        if (e < h_edges) {
            int R = e / (m - 1);
            int C = e % (m - 1);
            return {R * m + C, R * m + C + 1};
        } else {
            int ve = e - h_edges;
            int R = ve / m;
            int C = ve % m;
            return {R * m + C, (R + 1) * m + C};
        }
    }

    // Build the canonical comb spanning tree on m x m blocks (horizontal spine on row 0, vertical teeth down)
    std::vector<uint8_t> make_comb_tree() const {
        std::vector<uint8_t> t(num_edges, 0);
        for (int C = 0; C < m - 1; ++C) t[edge_h(0, C)] = 1;
        for (int R = 0; R < m - 1; ++R) {
            for (int C = 0; C < m; ++C) t[edge_v(R, C)] = 1;
        }
        return t;
    }
};

// Shared read-only transition tables across OpenMP threads (reduces L3 cache footprint).
struct SharedGridTables {
    int n, m, N, M, h_edges, num_edges;
    std::vector<int> tbl_blk;
    std::vector<uint8_t> tbl_quad;
    std::vector<int> tbl_turn;
    std::vector<int> tbl_cross;
    std::vector<int> tbl_cross_blk;
    std::vector<int> tbl_edge;

    explicit SharedGridTables(const SnakeGame& g)
        : n(g.n), m(g.m), N(g.N), M(g.M), h_edges(g.h_edges), num_edges(g.num_edges),
          tbl_blk(g.tbl_blk), tbl_quad(g.N), tbl_turn(g.tbl_turn),
          tbl_cross(g.tbl_cross), tbl_cross_blk(g.tbl_cross_blk), tbl_edge(g.tbl_edge) {
        for (int i = 0; i < N; ++i) tbl_quad[i] = static_cast<uint8_t>(g.cell_quad(i));
    }
};

// Cache-optimal exact-rules simulator:
// - Shares read-only GridTables across threads
// - Uses exact uniform rejection sampling for apple placement (O(N log N) total RNG draws per full game,
//   eliminating free_cells/free_pos random-access writes on every non-eating move!)
// - Hard collision check on every single move (zero approximation)
struct UltraSnakeGame {
    const SharedGridTables& tbl;
    const int n, m, N, M;
    std::vector<int> ring;
    std::vector<uint8_t> occ;
    std::vector<uint8_t> block_occ;
    int head_idx = 0;
    int tail_idx = 0;
    int len = 1;
    int apple = -1;
    int64_t moves = 0;
    int64_t decile_moves[10] = {0};
    int64_t decile_apples[10] = {0};
    int64_t moves_at_last_apple = 0;
    std::mt19937_64 rng;

    UltraSnakeGame(const SharedGridTables& tbl_, uint64_t seed)
        : tbl(tbl_), n(tbl_.n), m(tbl_.m), N(tbl_.N), M(tbl_.M),
          ring(N), occ(N, 0), block_occ(M, 0), rng(seed) {
        int start = static_cast<int>(uniform_u64(rng, static_cast<uint64_t>(N)));
        ring[0] = start;
        occ[start] = 1;
        block_occ[tbl.tbl_blk[start]] = 1;
        place_apple();
    }

    inline int head() const { return ring[head_idx]; }
    inline int tail() const { return ring[tail_idx]; }
    inline bool won() const { return len == N; }

    inline void place_apple() {
        if (len == N) {
            apple = -1;
            return;
        }
        const uint64_t N_u64 = static_cast<uint64_t>(N);
        while (true) {
            int c = static_cast<int>(uniform_u64(rng, N_u64));
            if (!occ[c]) {
                apple = c;
                return;
            }
        }
    }

    inline bool step_fast(int nxt) {
        if (__builtin_expect(nxt != apple, 1)) {
            int tcell = ring[tail_idx];
            if (++tail_idx == N) tail_idx = 0;
            if (__builtin_expect(nxt != tcell, 1)) {
                if (__builtin_expect(occ[nxt], 0)) {
                    throw std::runtime_error("Collision with own body!");
                }
                occ[tcell] = 0;
                occ[nxt] = 1;
                block_occ[tbl.tbl_blk[tcell]]--;
                block_occ[tbl.tbl_blk[nxt]]++;
            }
            if (++head_idx == N) head_idx = 0;
            ring[head_idx] = nxt;
            moves++;
            return false;
        } else {
            if (__builtin_expect(occ[nxt], 0)) {
                throw std::runtime_error("Collision with own body!");
            }
            occ[nxt] = 1;
            block_occ[tbl.tbl_blk[nxt]]++;
            if (++head_idx == N) head_idx = 0;
            ring[head_idx] = nxt;
            moves++;

            int dec = static_cast<int>((static_cast<int64_t>(len) * 10) / N);
            if (dec > 9) dec = 9;
            decile_moves[dec] += (moves - moves_at_last_apple);
            decile_apples[dec] += 1;
            moves_at_last_apple = moves;
            len++;
            place_apple();
            return true;
        }
    }
};
