#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;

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
static constexpr int MAX_N = 17;

uint64_t upow1[MAX_N * MAX_N + 1];
uint64_t upow2[MAX_N * MAX_N + 1];

struct Vec {
    int n;
    uint64_t v1[MAX_CACHE_N + 1];
    uint64_t v2[MAX_CACHE_N + 1];
};

struct DynVec {
    int n;
    uint64_t v1[MAX_N + 1];
    uint64_t v2[MAX_N + 1];
};

static inline void init_k1(Vec &x) {
    x.n = 1; x.v1[0] = 1; x.v1[1] = 1; x.v2[0] = 1; x.v2[1] = 1;
}
static inline void init_k1(DynVec &x) {
    x.n = 1; x.v1[0] = 1; x.v1[1] = 1; x.v2[0] = 1; x.v2[1] = 1;
}

template <typename A, typename B, typename C>
static inline void combine_union(const A &a, const B &b, C &out) {
    out.n = a.n + b.n;
    for (int s = 0; s <= out.n; ++s) { out.v1[s] = 0; out.v2[s] = 0; }
    for (int s1 = 0; s1 <= a.n; ++s1) {
        uint64_t p1 = a.v1[s1], q1 = a.v2[s1];
        for (int s2 = 0; s2 <= b.n; ++s2) {
            out.v1[s1 + s2] = addm(out.v1[s1 + s2], mulm(p1, b.v1[s2]));
            out.v2[s1 + s2] = addm(out.v2[s1 + s2], mulm(q1, b.v2[s2]));
        }
    }
}

template <typename A, typename B, typename C>
static inline void combine_join(const A &a, const B &b, C &out) {
    out.n = a.n + b.n;
    for (int s = 0; s <= out.n; ++s) { out.v1[s] = 0; out.v2[s] = 0; }
    for (int s1 = 0; s1 <= a.n; ++s1) {
        uint64_t p1 = a.v1[s1], q1 = a.v2[s1];
        for (int s2 = 0; s2 <= b.n; ++s2) {
            int e = s1 * s2;
            out.v1[s1 + s2] = addm(out.v1[s1 + s2], mulm(mulm(p1, b.v1[s2]), upow1[e]));
            out.v2[s1 + s2] = addm(out.v2[s1 + s2], mulm(mulm(q1, b.v2[s2]), upow2[e]));
        }
    }
}

static inline uint64_t eval_hash(const uint64_t *v, int n, uint64_t t0) {
    uint64_t acc = 0;
    for (int i = n; i >= 0; --i) acc = addm(mulm(acc, t0), v[i]);
    return acc;
}

static inline unsigned __int128 make_key(const DynVec &d) {
    return ((unsigned __int128)eval_hash(d.v1, d.n, T1) << 64) | eval_hash(d.v2, d.n, T2);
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

// Generic visitor for every graph in disc[n] or conn[n] using only cached conn/disc[1..14]
template <typename Fn>
void visit_level(int n, int op, int max_part, Fn &&fn) {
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
                for (int k = 0; k <= nxt.n; ++k) {
                    nxt.v1[k] = pool[i].v1[k];
                    nxt.v2[k] = pool[i].v2[k];
                }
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

int main() {
    upow1[0] = 1; upow2[0] = 1;
    for (int i = 1; i <= MAX_N * MAX_N; ++i) {
        upow1[i] = mulm(upow1[i - 1], U1);
        upow2[i] = mulm(upow2[i - 1], U2);
    }
    Vec k1; init_k1(k1);
    conn[1].push_back(k1);
    disc[1].push_back(k1);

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
    }
    cout << "Cache n<=14 built in " << chrono::duration<double>(chrono::steady_clock::now() - t_all).count() << "s\n";

    // Check ALL 7,305,788 connected cographs at n=17 (which covers ALL 14,611,576 cographs!)
    auto t0 = chrono::steady_clock::now();
    vector<unsigned __int128> hashes;
    hashes.reserve(7310000);
    uint64_t cntA = 0, cntB = 0, cntC = 0;

    // Case A: join partitions of 17 with max_part <= 14
    visit_level(17, 1, 14, [&](const DynVec &g) {
        hashes.push_back(make_key(g));
        cntA++;
    });
    cout << "  n=17 Case A (max_part <= 14): " << cntA << " (" << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s)\n";

    // Case B: join partitions of 17 containing 15: [15, 2] and [15, 1, 1]
    // For each g in disc[15], join with K2 (= disc[2][0]) and with K1*K1 (two K1s)
    DynVec k1d; init_k1(k1d);
    DynVec k1_k1; combine_join(k1d, k1d, k1_k1);
    visit_level(15, 0, 14, [&](const DynVec &d15) {
        DynVec out;
        // [15, 2]: disc[2] has only 1 graph (2K1)
        combine_join(d15, disc[2][0], out);
        hashes.push_back(make_key(out));
        // [15, 1, 1]: join with K1 * K1 (= K2)
        combine_join(d15, k1_k1, out);
        hashes.push_back(make_key(out));
        cntB += 2;
    });
    cout << "  n=17 Case B ([15, 2] and [15, 1, 1]): " << cntB << " (" << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s)\n";

    // Case C: join partition [16, 1] = g * K1 for every g in disc[16]!
    // disc[16] is:
    //   C1: union partitions of 16 with max_part <= 14
    //   C2: union partition [15, 1] = c15 + K1 for every c15 in conn[15]
    visit_level(16, 0, 14, [&](const DynVec &d16) {
        DynVec out;
        combine_join(d16, k1d, out);
        hashes.push_back(make_key(out));
        cntC++;
    });
    visit_level(15, 1, 14, [&](const DynVec &c15) {
        DynVec d16, out;
        combine_union(c15, k1d, d16);
        combine_join(d16, k1d, out);
        hashes.push_back(make_key(out));
        cntC++;
    });
    cout << "  n=17 Case C ([16, 1]): " << cntC << " (" << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "s)\n";

    uint64_t total_conn = cntA + cntB + cntC;
    sort(hashes.begin(), hashes.end());
    size_t cols = 0;
    for (size_t i = 1; i < hashes.size(); ++i) {
        if (hashes[i] == hashes[i - 1]) cols++;
    }
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "n=17 | total=" << (total_conn * 2)
         << " (conn=" << total_conn << ", expected=7305788) | E_G(t,u) cols=" << cols
         << " | " << dt << "s\n";
    return 0;
}
