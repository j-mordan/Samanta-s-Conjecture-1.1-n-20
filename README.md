# Reproduction Code: Samanta's Conjecture 1.1 & Bivariate Subset-Edge Polynomial Verification

[[https://zenodo.org/badge/DOI/10.5281/zenodo.25776828.svg]](https://doi.org/10.5281/zenodo.25776828)

Read the full report: [Computational and Algebraic Progress on Samanta’s Conjecture 1.1](<Computational and Algebraic Progress on Samanta’s Conjecture 1.1.html>)

This bundle reproduces all verified computational bounds, polynomial factorizations, and structural lemmas reported in *Computational and Algebraic Progress on Samanta's Conjecture 1.1*.

## Environment
- C++17 compiler with `__int128` support (`g++ -O3 -std=c++17`)
- Python 3.10+ with `sympy` (`python3 -c "import sympy"`)
- RAM: ~2.1 GB required for `check_E_n20`; ~1.3 GB for `check_E_n19`; < 500 MB for all others.

## Quick Verification (under 5 seconds)
```bash
python3 verify_all_results.py
```
Verifies:
1. Exact OEIS A000084 counts and cumulative sums (`n=1..12`: 65,031; `n=1..20`: 738,316,629; connected `n=2..13`: 101,469).
2. Brute-force 2^n-subset enumeration of `E_G(t,u) mod (2^61-1)` vs. recursive cotree evaluation on all 287 cographs (`n=1..7`).
3. Factor-Transfer Impossibility Lemma checks on `K_3` and `K_5`.
4. `2d`-Regular Odd-Order Divisibility Theorem on `C_5`, `C_7`, `(2K_2) ⊕ (3K_1)`, and `K_{3,3,3}`.
5. Non-cograph core-irreducibility counterexample `C_4` + pendant (`n=5`).
6. Universal-Plus-Isolated Cancellation Proposition on `(K_1 ⊕ C_5) ⊔ K_1` (`n=7`), plus non-divisibility on cograph `K_{1,3} ⊔ K_1` (`n=5`).

## Exhaustive `E_G(t,u)` Uniqueness Checks (C++17, `-O3`)
```bash
g++ -O3 -std=c++17 check_E_cographs.cpp -o check_E_cographs && ./check_E_cographs   # n=1..16 (~1.8s)
g++ -O3 -std=c++17 check_E_n17.cpp -o check_E_n17 && ./check_E_n17                  # n=17 (~4.4s)
g++ -O3 -std=c++17 check_E_n18.cpp -o check_E_n18 && ./check_E_n18                  # n=18 (~16.4s)
g++ -O3 -std=c++17 check_E_n19.cpp -o check_E_n19 && ./check_E_n19                  # n=19 (~54.4s)
g++ -O3 -std=c++17 check_E_n20.cpp -o check_E_n20 && ./check_E_n20                  # n=20 (~115s, ~2.05 GB RAM)
```
Expected: `0` collisions at every order `n = 1..20`, with exact `total` and `conn` counts matching OEIS A000084.

## Core Irreducibility Checks (`Q_H(t,u)` for connected cographs)
```bash
python3 check_core_irred_11_12.py   # n=11 (7,068 conn., ~22s) and n=12 (21,965 conn., ~84s)
python3 check_core_irred_13.py      # n=13 (68,954 conn., ~342s)
```
Expected: `0` reducible cores and `0` nonnegative factorizations at every order.

## How to Cite

If you use this code or verification data, please cite:

Jake Mordan (2026). *Computational and Algebraic Progress on Samanta’s Conjecture 1.1* (Version v1.0.0). Zenodo. https://doi.org/10.5281/zenodo.25776828
