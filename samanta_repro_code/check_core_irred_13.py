"""Exact core-irreducibility check for E_H(t, u) on all 68,954 connected cographs at n=13."""
import time
import sympy as sp
from test_ksf_cographs import generate_cographs_by_n
from check_core_irred_11_12 import E_dict_from_cotree, check_core_fast, t, u


def main():
    t0 = time.time()
    all_g, conn, disc = generate_cographs_by_n(13)
    cache = {}
    print(f"Generated cographs n<=13 in {time.time()-t0:.2f}s.", flush=True)

    tn = time.time()
    reducible_tu = 0
    reducible_core = []
    nonneg_factor = []
    max_mult = 0
    d_counts = {}

    for idx, ct in enumerate(conn[13]):
        ed = E_dict_from_cotree(ct, cache)
        ok, stripped, flist = check_core_fast(ed, 13)
        if stripped:
            reducible_tu += 1
            if len(stripped) > max_mult:
                max_mult = len(stripped)
            key = tuple(sorted(stripped))
            d_counts[key] = d_counts.get(key, 0) + 1
        if not ok:
            all_nn = all(
                all(c >= 0 for c in sp.Poly(f, t, u, domain="ZZ").coeffs())
                for f, _ in flist
            )
            reducible_core.append((ct, stripped, flist, all_nn))
            if all_nn:
                nonneg_factor.append((ct, stripped, flist))
        if (idx + 1) % 15000 == 0:
            print(f"  progress: {idx+1}/{len(conn[13])} ({time.time()-tn:.1f}s), red_core={len(reducible_core)}", flush=True)

    print(
        f"n=13 ({len(conn[13])} conn. cographs, {time.time()-tn:.1f}s): "
        f"{reducible_tu} with (tu^d+1) factors (max mult={max_mult}) | "
        f"{len(reducible_core)} with REDUCIBLE CORE Q_H(t,u) | "
        f"{len(nonneg_factor)} all-nonneg!",
        flush=True,
    )
    print("  (d) multiplicity histogram:", sorted(d_counts.items()))
    for ct, stripped, flist, all_nn in reducible_core[:10]:
        print(f"  REDUCIBLE CORE: ct={ct}, stripped={stripped}, all_nn={all_nn}")
        for f, m in flist:
            print(f"    ({f})^{m}")


if __name__ == "__main__":
    main()
