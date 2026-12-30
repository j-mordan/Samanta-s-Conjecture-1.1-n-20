#include <algorithm>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <vector>

using namespace std;

// Mersenne prime P = 2^61 - 1
// For n=20 (N = 256,738,751 connected cographs), expected birthday collisions
// for a single 61-bit hash is N^2 / (2P) ~= 0.014.
// Pass 1 checks ALL 256,738,751 hashes in 2.05 GB RAM (uint64_t).
// If ANY collision is found, we record the colliding hash values and re-run with seed 2!
static constexpr uint64_t P = (1ULL << 61) - 1;
static constexpr uint64_t T1 = 1234567891011ULL;
static constexpr uint64_t U1 = 987654321013ULL;
static constexpr uint64_t T2 = 3141592653589ULL;
static constexpr uint64_t U2 = 2718281828459ULL;

static inline uint64_t addm(uint64_t a, uint64_t b) {
    uint64_t c = a + b;
    return c >= P ? c - P : c;
}

static inline uint64_t mulm(uint64_t a, uint64_t b) {
    unsigned __int128 z = (unsigned __int128)a * b;
    uint64_t res = (uint64_t)(z & P) + (uint64_t)(z >> 61);
    return res >= P ? res - P : res;
}

static constexpr int MAX_CACHE_N = 14;
static constexpr int MAX_N = 20;

uint64_t upow[MAX_N * MAX_N + 1];
uint64_t t_seed, u_seed;

struct Vec {
    int n;
    uint64_t v[MAX_CACHE_N + 1];
};

struct DynVec {
    int n;
    uint64_t v[MAX_N + 1];
};

static inline void init_k1(Vec &x) { x.n = 1; x.v[0] = 1; x.v[1] = 1; }

template <typename A, typename B, typename C>
static inline void combine_union(const A &a, const B &b, C &out) {
    out.n = a.n + b.n;
    for (int s = 0; s <= out.n; ++s) out.v[s] = 0;
    for (int s1 = 0; s1 <= a.n; ++s1) {
        uint64_t p1 = a.v[s1];
        for (int s2 = 0; s2 <= b.n; ++s2) {
            out.v[s1 + s2] = addm(out.v[s1 + s2], mulm(p1, b.v[s2]));
        }
    }
}

template <typename A, typename B, typename C>
static inline void combine_join(const A &a, const B &b, C &out) {
    out.n = a.n + b.n;
    for (int s = 0; s <= out.n; ++s) out.v[s] = 0;
    for (int s1 = 0; s1 <= a.n; ++s1) {
        uint64_t p1 = a.v[s1];
        for (int s2 = 0; s2 <= b.n; ++s2) {
            out.v[s1 + s2] = addm(out.v[s1 + s2], mulm(mulm(p1, b.v[s2]), upow[s1 * s2]));
        }
    }
}

static inline uint64_t eval_hash(const uint64_t *v, int n) {
    uint64_t acc = 0;
    for (int i = n; i >= 0; --i) acc = addm(mulm(acc, t_seed), v[i]);
    return acc;
}

void gen_partitions(int target, int max_part, vector<int> &cur, vector<vector<int>> &out) {
    if (target == 0) {
        if (cur.size() >= 2) out.push_back(cur);
        return;
    }
    for (int p = min(target, max_part); p >= 1; --p) {
        cur.push_back(p);
        gen_partitions(target - p, p, cur, out);
        cur.pop_back();
    }
}

vector<pair<int,int>> group_part(const vector<int> &pt) {
    vector<pair<int,int>> g;
    for (int x : pt) {
        if (g.empty() || g.back().first != x) g.push_back({x, 1});
        else g.back().second++;
    }
    return g;
}

vector<Vec> conn[MAX_CACHE_N + 1];
vector<Vec> disc[MAX_CACHE_N + 1];
vector<Vec> all_g[6]; // needed up to r = 20 - 15 = 5

void rec_build_cache(const vector<pair<int,int>> &groups, int gi, int last_idx, int rem_mult,
                     const Vec &cur, int op, vector<Vec> &dest, bool has_cur) {
    int sz = groups[gi].first;
    const vector<Vec> &pool = (op == 0) ? conn[sz] : disc[sz];
    int sz_pool = (int)pool.size();
    for (int i = last_idx; i < sz_pool; ++i) {
        Vec nxt;
        if (!has_cur) nxt = pool[i];
        else if (op == 0) combine_union(cur, pool[i], nxt);
        else combine_join(cur, pool[i], nxt);
        if (rem_mult == 1) {
            if (gi + 1 == (int)groups.size()) dest.push_back(nxt);
            else rec_build_cache(groups, gi + 1, 0, groups[gi + 1].second, nxt, op, dest, true);
        } else {
            rec_build_cache(groups, gi, i, rem_mult - 1, nxt, op, dest, true);
        }
    }
}

void visit_level(int n, int op, int max_part, const function<void(const DynVec&)> &fn) {
    vector<vector<int>> parts;
    vector<int> cur;
    gen_partitions(n, max_part, cur, parts);
    const vector<Vec> *pools = (op == 0) ? conn : disc;

    auto rec = [&](auto &&self, const vector<pair<int,int>> &groups,
                   int gi, int last_idx, int rem_mult,
                   const DynVec &cv, bool has_cur) -> void {
        int sz = groups[gi].first;
        const vector<Vec> &pool = pools[sz];
        int sz_pool = (int)pool.size();
        for (int i = last_idx; i < sz_pool; ++i) {
            DynVec nxt;
            if (!has_cur) {
                nxt.n = pool[i].n;
                for (int k = 0; k <= nxt.n; ++k) nxt.v[k] = pool[i].v[k];
            } else if (op == 0) {
                combine_union(cv, pool[i], nxt);
            } else {
                combine_join(cv, pool[i], nxt);
            }
            if (rem_mult == 1) {
                if (gi + 1 == (int)groups.size()) fn(nxt);
                else self(self, groups, gi + 1, 0, groups[gi + 1].second, nxt, true);
            } else {
                self(self, groups, gi, i, rem_mult - 1, nxt, true);
            }
        }
    };

    for (const auto &pt : parts) {
        auto groups = group_part(pt);
        DynVec dummy; dummy.n = 0;
        rec(rec, groups, 0, 0, groups[0].second, dummy, false);
    }
}

// For m in [15..19], any partition with max_part p >= 15 has EXACTLY ONE part p
// and remaining sum r = m - p <= 5.
void visit_large(int m, int op, const function<void(const DynVec&)> &fn) {
    visit_level(m, op, 14, fn);
    for (int p = 15; p <= m - 1; ++p) {
        int r = m - p;
        visit_large(p, 1 - op, [&](const DynVec &g_p) {
            DynVec out;
            for (const auto &g_r : all_g[r]) {
                if (op == 0) combine_union(g_p, g_r, out);
                else combine_join(g_p, g_r, out);
                fn(out);
            }
        });
    }
}

int main() {
    t_seed = T1; u_seed = U1;
    upow[0] = 1;
    for (int i = 1; i <= MAX_N * MAX_N; ++i) upow[i] = mulm(upow[i - 1], u_seed);

    Vec k1; init_k1(k1);
    conn[1].push_back(k1);
    disc[1].push_back(k1);
    all_g[1].push_back(k1);

    auto t_all = chrono::steady_clock::now();
    for (int n = 2; n <= MAX_CACHE_N; ++n) {
        vector<vector<int>> parts;
        vector<int> cur;
        gen_partitions(n, n - 1, cur, parts);
        for (const auto &pt : parts) {
            auto groups = group_part(pt);
            Vec dummy; dummy.n = 0;
            rec_build_cache(groups, 0, 0, groups[0].second, dummy, 0, disc[n], false);
            rec_build_cache(groups, 0, 0, groups[0].second, dummy, 1, conn[n], false);
        }
        if (n <= 5) {
            all_g[n].insert(all_g[n].end(), conn[n].begin(), conn[n].end());
            all_g[n].insert(all_g[n].end(), disc[n].begin(), disc[n].end());
        }
    }
    cout << "Cache n<=14 built in " << chrono::duration<double>(chrono::steady_clock::now() - t_all).count() << "s\n" << flush;

    auto t0 = chrono::steady_clock::now();
    vector<uint64_t> hashes;
    hashes.reserve(256740000ULL);
    uint64_t cnt = 0;

    visit_level(20, 1, 14, [&](const DynVec &g) {
        hashes.push_back(eval_hash(g.v, g.n));
        cnt++;
    });
    cout << "  max_part<=14: " << cnt << " (" << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s)\n" << flush;

    for (int p = 15; p <= 19; ++p) {
        int r = 20 - p;
        uint64_t c_before = cnt;
        visit_large(p, 0, [&](const DynVec &g_p) {
            DynVec out;
            for (const auto &g_r : all_g[r]) {
                combine_join(g_p, g_r, out);
                hashes.push_back(eval_hash(out.v, out.n));
                cnt++;
            }
        });
        cout << "  max_part==" << p << ": " << (cnt - c_before) << " (" << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s)\n" << flush;
    }

    cout << "Sorting " << hashes.size() << " 61-bit hashes...\n" << flush;
    sort(hashes.begin(), hashes.end());
    vector<uint64_t> cols;
    for (size_t i = 1; i < hashes.size(); ++i) {
        if (hashes[i] == hashes[i - 1]) cols.push_back(hashes[i]);
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "n=20 | total=" << (cnt * 2)
         << " (conn=" << cnt << ", expected=256738751) | single-hash cols=" << cols.size()
         << " | " << dt << "s\n" << flush;
    for (size_t i = 0; i < min(cols.size(), (size_t)20); ++i) {
        cout << "  COL_HASH: " << cols[i] << "\n";
    }
    return 0;
}
