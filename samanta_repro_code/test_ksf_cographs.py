"""Test Samanta's Conjecture 1.1 (Nov 2026):
  "If G, H are nonisomorphic cographs, then their Kromatic symmetric functions differ: Xbar_G != Xbar_H."

By the inclusion-exclusion characterization (Samanta 2026, Crew-Pechenik-Spirkl 2023):
  Xbar_G = Xbar_H  IFF  G and H have the same multiset of independence polynomials I_{G[S]}(x)
  over all subsets S subseteq V(G)  (wait: we check the exact multiset AND note that
  equal multisets is 100% sufficient for Xbar_G = Xbar_H!).

Fast pruning invariants (all necessary for Xbar_G = Xbar_H):
  1. I_G(x) = independence polynomial of G
  2. |E(G)| = number of edges (from [x^2] I_G)
  3. Sorted multiset of I_{G - v}(x) for v in V(G)  (induced subgraphs of size n-1!)
  4. Exact multiset of I_{G[S]}(x) for all S subseteq V(G)  (for surviving collision buckets!)
"""
from collections import Counter, defaultdict
import time


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    res[i + j] += a * b
    return tuple(res)


def poly_add_join(p, q):
    """Independence polynomial of join G (+) H: I_G(x) + I_H(x) - 1."""
    L = max(len(p), len(q))
    res = [0] * L
    for i, a in enumerate(p):
        res[i] += a
    for i, b in enumerate(q):
        res[i] += b
    res[0] -= 1
    return tuple(res)


def generate_cographs_by_n(max_n):
    """Generate all unlabeled cographs as canonical cotrees.
    Represent a cograph with n >= 2 as (op, (child1, child2, ...)) where:
      - op = 0 for disjoint union (disconnected, >=2 connected children)
      - op = 1 for join (coconnected, >=2 coconnected children)
      - n = 1 is represented by None.
    To avoid duplicates, children are sorted tuples and all have opposite op (or are None).
    """
    conn = {1: [None]}   # connected cographs (op = 1, or K_1)
    disc = {1: []}       # disconnected cographs (op = 0)
    all_g = {1: [None]}

    def partitions_into_ge2(n, max_part, min_size=1):
        """Yield nonincreasing tuples of ints summing to n, length >= 2."""
        if n == 0:
            return
        def rec(rem, max_p, acc):
            if rem == 0:
                if len(acc) >= 2:
                    yield tuple(acc)
                return
            for p in range(min(rem, max_p), min_size - 1, -1):
                acc.append(p)
                yield from rec(rem - p, p, acc)
                acc.pop()
        yield from rec(n, max_part, [])

    def choose_multiset(pool, count):
        """Yield nondecreasing index tuples of length count from pool."""
        def rec(start, left, acc):
            if left == 0:
                yield tuple(acc)
                return
            for i in range(start, len(pool)):
                acc.append(pool[i])
                yield from rec(i, left - 1, acc)
                acc.pop()
        yield from rec(0, count, [])

    def gen_from_part(part, comp_dict):
        """Group equal part sizes and take cartesian product of multisets."""
        groups = []
        i = 0
        while i < len(part):
            j = i
            while j < len(part) and part[j] == part[i]:
                j += 1
            groups.append((part[i], j - i))
            i = j

        def rec(gidx, acc):
            if gidx == len(groups):
                yield tuple(acc)
                return
            sz, mult = groups[gidx]
            pool = comp_dict[sz]
            for ms in choose_multiset(pool, mult):
                acc.extend(ms)
                yield from rec(gidx + 1, acc)
                del acc[-mult:]
        yield from rec(0, [])

    for n in range(2, max_n + 1):
        d_list = []
        c_list = []
        # Disconnected cographs = disjoint union of >=2 connected cographs
        for part in partitions_into_ge2(n, n - 1):
            for kids in gen_from_part(part, conn):
                d_list.append((0, kids))
        # Connected cographs = join of >=2 (disconnected or K_1) cographs
        non_conn = {sz: ([None] if sz == 1 else disc[sz]) for sz in range(1, n)}
        for part in partitions_into_ge2(n, n - 1):
            for kids in gen_from_part(part, non_conn):
                c_list.append((1, kids))
        disc[n] = d_list
        conn[n] = c_list
        all_g[n] = d_list + c_list
    return all_g, conn, disc


def cotree_indep_poly(t):
    if t is None:
        return (1, 1)
    op, kids = t
    if op == 0:
        p = (1,)
        for ch in kids:
            p = poly_mul(p, cotree_indep_poly(ch))
        return p
    else:
        p = (1,)
        for ch in kids:
            p = poly_add_join(p, cotree_indep_poly(ch))
        return p


def cotree_edges(t, n_cache=None):
    """Return (n, m) for cotree."""
    if t is None:
        return 1, 0
    op, kids = t
    if op == 0:
        nt = 0
        mt = 0
        for ch in kids:
            nc, mc = cotree_edges(ch)
            nt += nc
            mt += mc
        return nt, mt
    else:
        nt = 0
        mt = 0
        sizes = []
        for ch in kids:
            nc, mc = cotree_edges(ch)
            sizes.append(nc)
            nt += nc
            mt += mc
        cross = sum(sizes[i] * sizes[j] for i in range(len(sizes)) for j in range(i + 1, len(sizes)))
        return nt, mt + cross


def cotree_to_adj(t):
    """Return adjacency bitmask list for a cotree."""
    n = 0
    adj = []

    def build(node):
        nonlocal n
        if node is None:
            v = n
            n += 1
            adj.append(0)
            return [v]
        op, kids = node
        blocks = [build(ch) for ch in kids]
        if op == 1:
            for i in range(len(blocks)):
                mi = 0
                for v in blocks[i]:
                    mi |= 1 << v
                for j in range(i + 1, len(blocks)):
                    mj = 0
                    for u in blocks[j]:
                        mj |= 1 << u
                    for v in blocks[i]:
                        adj[v] |= mj
                    for u in blocks[j]:
                        adj[u] |= mi
        res = []
        for b in blocks:
            res.extend(b)
        return res

    build(t)
    return n, adj


def indep_poly_bitmask(mask, adj, memo):
    """Exact independence polynomial of induced subgraph on bitmask."""
    if mask == 0:
        return (1,)
    if mask in memo:
        return memo[mask]
    lsb = mask & -mask
    v = lsb.bit_length() - 1
    rest = mask ^ lsb
    # Exclude v
    p0 = indep_poly_bitmask(rest, adj, memo)
    # Include v (exclude neighbors)
    p1 = indep_poly_bitmask(rest & ~adj[v], adj, memo)
    L = max(len(p0), len(p1) + 1)
    res = [0] * L
    for i, a in enumerate(p0):
        res[i] += a
    for i, b in enumerate(p1):
        res[i + 1] += b
    ans = tuple(res)
    memo[mask] = ans
    return ans


def fast_signature(t):
    """Fast necessary invariant for equal KSF: (I_G, sorted degrees, sorted I_{G-v})."""
    ig = cotree_indep_poly(t)
    n, adj = cotree_to_adj(t)
    degs = tuple(sorted(bin(adj[v]).count("1") for v in range(n)))
    full = (1 << n) - 1
    memo = {}
    sub_nm1 = tuple(sorted(indep_poly_bitmask(full ^ (1 << v), adj, memo) for v in range(n)))
    return (ig, degs, sub_nm1)


def full_indep_multiset(t):
    """Exact multiset of I_{G[S]}(x) over ALL 2^n induced subgraphs S subseteq V(G)."""
    n, adj = cotree_to_adj(t)
    memo = {}
    cnt = Counter()
    for mask in range(1 << n):
        cnt[indep_poly_bitmask(mask, adj, memo)] += 1
    return tuple(sorted(cnt.items()))


def main():
    t0 = time.time()
    all_g, conn, disc = generate_cographs_by_n(12)
    print("Unlabeled cograph counts (OEIS A000084 = 2 * A000669 for n>=2):")
    for n in range(1, 13):
        print(f"  n={n:>2}: {len(all_g[n]):>6} (connected={len(conn[n]):>5}, disconnected={len(disc[n]):>5})")
    print(f"Generated through n=12 in {time.time()-t0:.2f}s\n")

    print("Checking for KSF collisions on CONNECTED cographs (note: disconnected follow by complement/union):")
    for n in range(2, 13):
        t1 = time.time()
        # First bucket by I_G(x) only (ultra-fast!)
        by_ig = defaultdict(list)
        for t in conn[n]:
            by_ig[cotree_indep_poly(t)].append(t)
        ig_collisions = [grp for grp in by_ig.values() if len(grp) >= 2]
        # Refine by (I_G, degs, I_{G-v})
        exact_pairs = []
        sig_collisions = 0
        for grp in ig_collisions:
            by_sig = defaultdict(list)
            for t in grp:
                by_sig[fast_signature(t)].append(t)
            for sgrp in by_sig.values():
                if len(sgrp) >= 2:
                    sig_collisions += 1
                    # Check FULL induced-subgraph I_{G[S]} multiset
                    by_full = defaultdict(list)
                    for t in sgrp:
                        by_full[full_indep_multiset(t)].append(t)
                    for fgrp in by_full.values():
                        if len(fgrp) >= 2:
                            exact_pairs.append(fgrp)
        dt = time.time() - t1
        print(f"  n={n:>2} ({len(conn[n]):>5} conn): I_G buckets>=2: {len(ig_collisions):>4}, "
              f"sig buckets>=2: {sig_collisions:>2}, EXACT KSF collisions: {len(exact_pairs)} in {dt:.2f}s")
        if exact_pairs:
            print("  *** COUNTEREXAMPLE CANDIDATE FOUND TO SAMANTA CONJECTURE 1.1! ***")
            for pair in exact_pairs:
                print("    Group:", pair)
            return


if __name__ == "__main__":
    main()
