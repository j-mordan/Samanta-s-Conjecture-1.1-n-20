"""Minimal independent verifier for all theorems, lemmas, counts, and counterexamples
reported for Samanta's Conjecture 1.1 and E_G(t,u) / J_tilde_G.
"""
import sympy as sp
from test_ksf_cographs import generate_cographs_by_n, cotree_to_adj

t, u = sp.symbols("t u")
P = (1 << 61) - 1
T1, U1 = 1234567891011, 987654321013
T2, U2 = 3141592653589, 2718281828459


def adj_from_edges(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def brute_E_sympy(n, edges):
    adj = adj_from_edges(n, edges)
    expr = 0
    for mask in range(1 << n):
        sz = bin(mask).count("1")
        e = 0
        for i in range(n):
            if (mask >> i) & 1:
                for j in range(i + 1, n):
                    if ((mask >> j) & 1) and ((adj[i] >> j) & 1):
                        e += 1
        expr += t ** sz * u ** e
    return sp.expand(expr)


def brute_E_mod(n, adj, t0, u0):
    acc = 0
    for mask in range(1 << n):
        sz = bin(mask).count("1")
        e = 0
        for i in range(n):
            if (mask >> i) & 1:
                for j in range(i + 1, n):
                    if ((mask >> j) & 1) and ((adj[i] >> j) & 1):
                        e += 1
        acc = (acc + pow(t0, sz, P) * pow(u0, e, P)) % P
    return acc


def rec_E_vec(ct, u0):
    if ct is None:
        return [1, 1]
    op, cs = ct
    res = rec_E_vec(cs[0], u0)
    for ch in cs[1:]:
        b = rec_E_vec(ch, u0)
        nxt = [0] * (len(res) + len(b) - 1)
        for s1, p1 in enumerate(res):
            for s2, p2 in enumerate(b):
                mult = pow(u0, s1 * s2, P) if op == 1 else 1
                nxt[s1 + s2] = (nxt[s1 + s2] + p1 * p2 * mult) % P
        res = nxt
    return res


def eval_vec(vec, t0):
    acc = 0
    for c in reversed(vec):
        acc = (acc * t0 + c) % P
    return acc


def J_tilde_sympy(n, adj):
    max_k = 0
    ind_counts = []
    for mask in range(1 << n):
        cnt = {}
        sub = mask
        while sub:
            ok = True
            tmp = sub
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                if adj[v] & sub:
                    ok = False
                    break
                tmp ^= lsb
            if ok:
                k = bin(sub).count("1")
                cnt[k] = cnt.get(k, 0) + 1
                if k > max_k:
                    max_k = k
            sub = (sub - 1) & mask
        ind_counts.append((mask, cnt))
    zs = sp.symbols(f"z1:{max_k+1}")
    if max_k == 1:
        zs = (zs,)
    expr = 0
    for mask, cnt in ind_counts:
        sign = -1 if ((n - bin(mask).count("1")) & 1) else 1
        term = sign
        for k, c in cnt.items():
            term *= zs[k - 1] ** c
        expr += term
    return sp.expand(expr), zs


def main():
    # 1. OEIS A000084 sums
    a000084 = [
        1, 2, 4, 10, 24, 66, 180, 522, 1532, 4624,
        14136, 43930, 137908, 437502, 1399068, 4507352,
        14611576, 47633486, 156047204, 513477502,
    ]
    assert sum(a000084[:12]) == 65031
    assert sum(a000084) == 738316629
    assert sum(a // 2 for a in a000084[1:13]) == 101469
    N20 = a000084[-1] // 2
    print(f"[OK] OEIS A000084 sums: n<=12 is 65,031; n<=20 is 738,316,629 ({738316629/65031:.1f}x); E[col] at n=20 = {N20*(N20-1)/(2*P):.5f}")

    # 2. Brute-force vs recursive E_G(t,u) mod P for all n=1..7 cographs
    all_g, _, _ = generate_cographs_by_n(7)
    checked = 0
    for n in range(1, 8):
        for ct in all_g[n]:
            nn, adj = cotree_to_adj(ct)
            assert brute_E_mod(nn, adj, T1, U1) == eval_vec(rec_E_vec(ct, U1), T1)
            assert brute_E_mod(nn, adj, T2, U2) == eval_vec(rec_E_vec(ct, U2), T2)
            checked += 1
    print(f"[OK] Brute-force vs recursive E_G(t,u) mod (2^61-1) matches on all {checked} cographs (n=1..7).")

    # 3. 2d-Regular Odd-Order Divisibility Theorem
    reg_cases = [
        ("K3", 3, [(0, 1), (1, 2), (0, 2)], 1),
        ("K5", 5, [(i, j) for i in range(5) for j in range(i + 1, 5)], 2),
        ("C5", 5, [(i, (i + 1) % 5) for i in range(5)], 1),
        ("C7", 7, [(i, (i + 1) % 7) for i in range(7)], 1),
        ("(2K2)*(3K1)", 7, [(0, 1), (2, 3)] + [(a, b) for a in range(4) for b in range(4, 7)], 2),
        ("K_{3,3,3}", 9, [(a, b) for a in range(9) for b in range(a + 1, 9) if a // 3 != b // 3], 3),
    ]
    for name, n, edges, d in reg_cases:
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1; deg[b] += 1
        assert n % 2 == 1 and all(x == 2 * d for x in deg)
        E = brute_E_sympy(n, edges)
        q, r = sp.div(E, t * u ** d + 1, t, u, domain="ZZ")
        assert r == 0
        assert sp.Poly(q, t, u).coeff_monomial(t * u ** d) == -1
    print("[OK] 2d-Regular Odd-Order Divisibility & Factor-Transfer verified on K3, K5, C5, C7, (2K2)*(3K1), K_{3,3,3}.")

    # 4. Non-cograph counterexample to E_G core irreducibility (C4 + pendant)
    E_c4p = brute_E_sympy(5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3)])
    f1 = t ** 2 * u ** 2 + t * u + t + 1
    f2 = t ** 3 * u ** 3 + 2 * t ** 2 * u + t ** 2 - t * u + 4 * t + 1
    assert sp.expand(f1 * f2 - E_c4p) == 0
    print("[OK] n=5 non-cograph (C4 + pendant) factorization verified exact.")

    # 5. Universal-Plus-Isolated Cancellation Proposition on (K1*C5)+K1 vs cograph K_{1,3}+K1
    adj_k1c5k1 = [28, 52, 19, 49, 47, 26, 0]
    J_k1c5k1, zs = J_tilde_sympy(7, adj_k1c5k1)
    _, r = sp.div(J_k1c5k1, zs[0] * zs[1] - 1, *zs, domain="ZZ")
    assert r == 0
    adj_ck1 = adj_from_edges(5, [(0, 1), (0, 2), (0, 3)])
    J_ck1, zs_ck1 = J_tilde_sympy(5, adj_ck1)
    _, r_ck1 = sp.div(J_ck1, zs_ck1[0] * zs_ck1[1] - 1, *zs_ck1, domain="ZZ")
    assert r_ck1 != 0
    print("[OK] (K1*C5)+K1 divisible by (z1*z2-1) in Z[z1,z2,z3]; cograph K_{1,3}+K1 is NOT.")
    print("\nALL INDEPENDENT VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
