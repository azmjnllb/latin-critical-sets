# Large critical sets in Latin squares with linear deficit

Let lcs(N) be the largest size of a uniquely completable partial Latin square in which every entry is indispensable. We prove **N² − lcs(N) = Θ(N)** by constructing critical sets for every N ≥ 2901 and bounding the deficit from below. The construction gives deficit less than 351N. In particular, every N ≥ 123201 violates both [Bean–Mahmoodian bounds](https://richardbean.id.au/papers/newbound.pdf).

[Richard Bean](https://richardbean.id.au/oeis.html) reports that in October 2026 he obtained a critical set of size 900 at order 33 contradicting Conjecture 1 and examples starting at order 13 contradicting Conjecture 2. The order-33 deficit is 189, and 189² = 35,721 < 33³ = 35,937. We cite Bean’s report without independently checking his grids. The examples at orders 6539 and 9216 illustrate our construction. We claim neither the first counterexamples nor the smallest orders.

See the [English paper](Latin-Phase-III/PAPER.md), [construction](Latin-Phase-III/PROOF.md), [counting argument](Latin-Phase-III/UPPER.md) and [extended Lean guide](Extensions/README.md).

| Result | Lean declarations |
|---|---|
| lcs(6539) ≥ 42,230,320 and lcs(9216) ≥ 84,051,968 | Series.small, Third.beanMahmoodian |
| Conjecture 2, using integer comparisons | Third.conjectureTwoFalse, Series.powerTwo |
| Multiples of 64 and the general construction for N ≥ 2901 | Series.family, Series.allOrders |
| Counting bound and linear deficit | Count.upper, Series.combined, Series.linear |

The witnesses are compact construction data. We do not determine the exact maxima at these orders. Lean uses finite tables for selected parameters. The general matching arguments for arbitrary parameters and analytic translations to real powers are outside the formalization.

## Reproduction

Use Python 3.10+ without optimization and Lean 4.36.0. From a fresh extraction run:

~~~text
python integrity.py
cd Latin-Phase-III
python integrity.py
python audit.py
cd ../Extensions
python recheck.py
~~~

The audit checks local changes for 256 types. The last command rebuilds all 15 base and 23 extension modules and prints 12 PASS lines. Keep both directories together. The optional full-square script smaller.py requires NumPy. No NumPy or Mathlib is needed above.

The construction uses native_decide for finite checks, so the Lean native compiler and runtime are trusted. [Reference output](Extensions/recheck.log) lists the generated axioms and per-theorem counts. Count.upper and Series.gap9216 use only propext, Classical.choice and Quot.sound. The base guide concerns the 15 original modules alone. No generalized Sudoku files are required.

## Credits and status

Soichiro Kanamori. OpenAI Codex assisted with research and preparation of the proof materials. This work has not been peer reviewed. No priority claim is made.
Reference: R. Bean and E. S. Mahmoodian, [A new bound on the size of the largest critical set in a Latin square](https://richardbean.id.au/papers/newbound.pdf), Discrete Mathematics 267 (2003), 13–21, §4.

<!-- citation -->
## Citation
Soichiro Kanamori (2026). Large critical sets in Latin squares with linear deficit (v1.0.0) [Dataset]. [Zenodo](https://doi.org/10.5281/zenodo.25450196) · [GitHub Release](https://github.com/azmjnllb/latin-critical-sets/releases/tag/v1.0.0) · [License scope](LICENSE.md)
