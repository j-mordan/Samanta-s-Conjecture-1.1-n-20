#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using namespace std;

// Mersenne prime P = 2^61 - 1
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

// Each cograph of size n has E-vectors for both U1 and U2: arrays of length n+1.
// For compactness during search, we store for n <= 14 the actual vectors (size <= 15).
// For n == 15 and n == 16, we generate on the fly and only store the 128-bit hash!
static constexpr int MAX_CACHE_N = 14;
static constexpr int MAX_N = 16;

uint64_t upow1[MAX_N * MAX_N + 1];
uint64_t upow2[MAX_N * MAX_N + 1];

struct Vec {
    int n;
    uint64_t v1[MAX_CACHE_N + 1];
    uint64_t v2[MAX_CACHE_N + 1];
};

// Dynamic vector for combining up to MAX_N
struct DynVec {
    int n;
    uint64_t v1[MAX_N + 1];
    uint64_t v2[MAX_N + 1];
};

static inline void init_k1(Vec &x) {
    x.n = 1;
    x.v1[0] = 1; x.v1[1] = 1;
    x.v2[0] = 1; x.v2[1] = 1;
}

static inline void init_k1(DynVec &x) {
    x.n = 1;
    x.v1[0] = 1; x.v1[1] = 1;
    x.v2[0] = 1; x.v2[1] = 1;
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
            uint64_t t1 = mulm(mulm(p1, b.v1[s2]), upow1[e]);
            uint64_t t2 = mulm(mulm(q1, b.v2[s2]), upow2[e]);
            out.v1[s1 + s2] = addm(out.v1[s1 + s2], t1);
            out.v2[s1 + s2] = addm(out.v2[s1 + s2], t2);
        }
    }
}

// Complement of a vector: e(comp(G)[S]) = binom(|S|, 2) - e(G[S])
// Wait: we can compute E(comp(G)) directly by flipping union<->join!
// In fact, we generate disc[n] directly from {K1} U conn[2..n-1] using union,
// and conn[n] directly from {K1} U disc[2..n-1] using join!

static inline uint64_t eval_hash(const uint64_t *v, int n, uint64_t t0) {
    uint64_t acc = 0;
    for (int i = n; i >= 0; --i) {
        acc = addm(mulm(acc, t0), v[i]);
    }
    return acc;
}

static inline unsigned __int128 make_key(const DynVec &d) {
    uint64_t h1 = eval_hash(d.v1, d.n, T1);
    uint64_t h2 = eval_hash(d.v2, d.n, T2);
    return ((unsigned __int128)h1 << 64) | h2;
}

struct Hash128 {
    size_t operator()(const unsigned __int128 &k) const noexcept {
        uint64_t lo = (uint64_t)k;
        uint64_t hi = (uint64_t)(k >> 64);
        lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
        return (size_t)lo;
    }
};

// Partition generator for integer partitions of target into parts in [1..max_part] with >= 2 parts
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

vector<Vec> conn[MAX_CACHE_N + 1];
vector<Vec> disc[MAX_CACHE_N + 1];

// Generate all multisets of a given size group and recurse to next group
void rec_build_cache(const vector<pair<int,int>> &groups, int gi, int last_idx, int rem_mult,
                     const Vec &cur, int op, vector<Vec> &dest, bool has_cur) {
    if (gi == (int)groups.size()) {
        dest.push_back(cur);
        return;
    }
    int sz = groups[gi].first;
    const vector<Vec> &pool = (op == 0) ? conn[sz] : disc[sz];
    int sz_pool = (int)pool.size();
    for (int i = last_idx; i < sz_pool; ++i) {
        Vec nxt;
        if (!has_cur) {
            nxt = pool[i];
        } else if (op == 0) {
            combine_union(cur, pool[i], nxt);
        } else {
            combine_join(cur, pool[i], nxt);
        }
        if (rem_mult == 1) {
            if (gi + 1 == (int)groups.size()) {
                dest.push_back(nxt);
            } else {
                rec_build_cache(groups, gi + 1, 0, groups[gi + 1].second, nxt, op, dest, true);
            }
        } else {
            rec_build_cache(groups, gi, i, rem_mult - 1, nxt, op, dest, true);
        }
    }
}

void rec_hash_check(const vector<pair<int,int>> &groups, int gi, int last_idx, int rem_mult,
                    const DynVec &cur, bool has_cur,
                    vector<unsigned __int128> &hashes, uint64_t &cnt) {
    int sz = groups[gi].first;
    const vector<Vec> &pool = disc[sz];
    int sz_pool = (int)pool.size();
    for (int i = last_idx; i < sz_pool; ++i) {
        DynVec nxt;
        if (!has_cur) {
            nxt.n = pool[i].n;
            for (int k = 0; k <= nxt.n; ++k) {
                nxt.v1[k] = pool[i].v1[k];
                nxt.v2[k] = pool[i].v2[k];
            }
        } else {
            combine_join(cur, pool[i], nxt);
        }
        if (rem_mult == 1) {
            if (gi + 1 == (int)groups.size()) {
                hashes.push_back(make_key(nxt));
                cnt++;
            } else {
                rec_hash_check(groups, gi + 1, 0, groups[gi + 1].second, nxt, true, hashes, cnt);
            }
        } else {
            rec_hash_check(groups, gi, i, rem_mult - 1, nxt, true, hashes, cnt);
        }
    }
}

// Actually, for n=16, we can also check disc[15] directly from conn[15] via complement?
// No: to build conn[16], we need disc[15]!
// To avoid storing all 700k Vec[16] for disc[15] (180 MB), let's just store disc[15] as Vec15!
// 700k * 16 * 8 * 2 bytes = ~180 MB — totally fits in RAM!
int main() {
    upow1[0] = 1; upow2[0] = 1;
    for (int i = 1; i <= MAX_N * MAX_N; ++i) {
        upow1[i] = mulm(upow1[i - 1], U1);
        upow2[i] = mulm(upow2[i - 1], U2);
    }

    // For size 1, both conn[1] and disc[1] hold K1 as base building block
    Vec k1; init_k1(k1);
    conn[1].push_back(k1);
    disc[1].push_back(k1);

    cout << "Building exact double-mod E_G(t,u) vectors for all cographs n=1.." << MAX_CACHE_N << "...\n";
    for (int n = 2; n <= MAX_CACHE_N; ++n) {
        auto t0 = chrono::steady_clock::now();
        vector<vector<int>> parts;
        vector<int> cur;
        gen_partitions(n, n - 1, cur, parts);
        for (const auto &pt : parts) {
            vector<pair<int,int>> groups;
            for (int x : pt) {
                if (groups.empty() || groups.back().first != x) groups.push_back({x, 1});
                else groups.back().second++;
            }
            Vec dummy; dummy.n = 0;
            rec_build_cache(groups, 0, 0, groups[0].second, dummy, 0, disc[n], false);
            rec_build_cache(groups, 0, 0, groups[0].second, dummy, 1, conn[n], false);
        }
        // Check hash uniqueness across conn[n] (suffices for all_g[n] by complementation!)
        vector<unsigned __int128> hashes;
        hashes.reserve(conn[n].size());
        for (const auto &v : conn[n]) {
            uint64_t h1 = eval_hash(v.v1, v.n, T1);
            uint64_t h2 = eval_hash(v.v2, v.n, T2);
            hashes.push_back(((unsigned __int128)h1 << 64) | h2);
        }
        sort(hashes.begin(), hashes.end());
        size_t cols = 0;
        for (size_t i = 1; i < hashes.size(); ++i) {
            if (hashes[i] == hashes[i - 1]) cols++;
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "n=" << n << " | total=" << (conn[n].size() * 2)
             << " (conn=" << conn[n].size() << ") | E_G(t,u) cols=" << cols
             << " | " << dt << "s\n";
    }

    // Now build disc[15] directly on-the-fly for conn[16]?
    // First check conn[15] (uses disc[1..14])
    {
        auto t0 = chrono::steady_clock::now();
        vector<vector<int>> parts;
        vector<int> cur;
        gen_partitions(15, 14, cur, parts);
        vector<unsigned __int128> hashes;
        hashes.reserve(700000);
        uint64_t cnt = 0;
        for (const auto &pt : parts) {
            vector<pair<int,int>> groups;
            for (int x : pt) {
                if (groups.empty() || groups.back().first != x) groups.push_back({x, 1});
                else groups.back().second++;
            }
            DynVec dummy; dummy.n = 0;
            rec_hash_check(groups, 0, 0, groups[0].second, dummy, false, hashes, cnt);
        }
        sort(hashes.begin(), hashes.end());
        size_t cols = 0;
        for (size_t i = 1; i < hashes.size(); ++i) {
            if (hashes[i] == hashes[i - 1]) cols++;
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "n=15 | total=" << (cnt * 2)
             << " (conn=" << cnt << ") | E_G(t,u) cols=" << cols
             << " | " << dt << "s\n";
    }

    // Now check n=16! Notice we can check disc[16] instead of conn[16] by symmetry, OR build conn[15] first.
    // A connected cograph of size 16 is a join of parts in [1..15] summing to 16:
    //  - Case A: largest part is <= 14 (uses only disc[1..14], ALREADY in RAM!)
    //  - Case B: largest part is 15 -> the partition is EXACTLY [15, 1] (i.e. K1 * G for G in disc[15]!).
    //  AND for disc[15], we compute E_G(t,u) directly by iterating union-partitions of 15 from conn[1..14]!
    //  SO WE NEVER NEED TO STORE disc[15] IN RAM AT ALL!!
    {
        auto t0 = chrono::steady_clock::now();
        vector<unsigned __int128> hashes;
        hashes.reserve(2300000);
        uint64_t cnt = 0;
        // Case A: partitions of 16 with max_part <= 14
        vector<vector<int>> parts;
        vector<int> cur;
        gen_partitions(16, 14, cur, parts);
        for (const auto &pt : parts) {
            vector<pair<int,int>> groups;
            for (int x : pt) {
                if (groups.empty() || groups.back().first != x) groups.push_back({x, 1});
                else groups.back().second++;
            }
            DynVec dummy; dummy.n = 0;
            rec_hash_check(groups, 0, 0, groups[0].second, dummy, false, hashes, cnt);
        }
        cout << "  n=16 Case A (max part <= 14): " << cnt << " conn. cographs\n";

        // Case B: [15, 1] -> generate every g in disc[15] on the fly from conn[1..14] and join with K1!
        vector<vector<int>> parts15;
        cur.clear();
        gen_partitions(15, 14, cur, parts15);
        DynVec k1d; init_k1(k1d);
        uint64_t cntB = 0;

        auto rec_disc15_join_k1 = [&](auto &&self, const vector<pair<int,int>> &groups,
                                      int gi, int last_idx, int rem_mult,
                                      const DynVec &cvec, bool has_cur) -> void {
            int sz = groups[gi].first;
            const vector<Vec> &pool = conn[sz];
            int sz_pool = (int)pool.size();
            for (int i = last_idx; i < sz_pool; ++i) {
                DynVec nxt;
                if (!has_cur) {
                    nxt.n = pool[i].n;
                    for (int k = 0; k <= nxt.n; ++k) {
                        nxt.v1[k] = pool[i].v1[k];
                        nxt.v2[k] = pool[i].v2[k];
                    }
                } else {
                    combine_union(cvec, pool[i], nxt);
                }
                if (rem_mult == 1) {
                    if (gi + 1 == (int)groups.size()) {
                        // Now join with K1!
                        DynVec joined;
                        combine_join(nxt, k1d, joined);
                        hashes.push_back(make_key(joined));
                        cntB++;
                    } else {
                        self(self, groups, gi + 1, 0, groups[gi + 1].second, nxt, true);
                    }
                } else {
                    self(self, groups, gi, i, rem_mult - 1, nxt, true);
                }
            }
        };

        for (const auto &pt : parts15) {
            vector<pair<int,int>> groups;
            for (int x : pt) {
                if (groups.empty() || groups.back().first != x) groups.push_back({x, 1});
                else groups.back().second++;
            }
            DynVec dummy; dummy.n = 0;
            rec_disc15_join_k1(rec_disc15_join_k1, groups, 0, 0, groups[0].second, dummy, false);
        }
        cout << "  n=16 Case B ([15, 1]): " << cntB << " conn. cographs\n";
        cnt += cntB;

        sort(hashes.begin(), hashes.end());
        size_t cols = 0;
        for (size_t i = 1; i < hashes.size(); ++i) {
            if (hashes[i] == hashes[i - 1]) cols++;
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "n=16 | total=" << (cnt * 2)
             << " (conn=" << cnt << ") | E_G(t,u) cols=" << cols
             << " | " << dt << "s\n";
    }
    return 0;
}
