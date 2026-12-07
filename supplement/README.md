# Transversals in subsquares of small group tables — supplement

Josh Bald, Draft v2, 6 December 2026. Supplement to the paper
"Transversals in subsquares of small group tables: Snevily's problem for
non-abelian groups of odd order" (`paper.pdf`, source `paper.tex` + `tables.tex`).

## Claims and where they are checked

| Claim | Program | Log |
|---|---|---|
| Lemma 2.1, Lemma 2.3, Prop 1.4 (k <= 3, k >= n-1), Lemma 2.2 for E2 — formal proofs | Lean 4.25.0 + Mathlib v4.25.0, `lean/Segre/SnevilySubsquare.lean` (561 lines, no sorry) | `lean/Check.lean` (statements and axioms: propext, Classical.choice, Quot.sound) |
| Thm 1.2: every subsquare of `[21,1]`, `[27,3]`, `[27,4]` has a transversal (all k) | `snev.c` via `run_full.sh` | `logs/G21.log`, `logs/G27a.log`, `logs/G27b.log` |
| Thm 1.3: ranges of k for the 17 non-abelian groups of odd order 39..99 | `snev.c` via `run_partial.py` | `logs/partial/SG_n_i.log` |
| Prop 1.4, k = 3 (any 3x3 Latin array has a transversal; also checked by brute force for intercalate-free arrays) | proof in paper; `k3_lemma.py` | `logs/k3_lemma.log` |
| Thm 1.5: for all groups of order <= 24 the subsquares without transversal are exactly types E1/E2 | `snev.c` via `run_even.sh`, then `classify_exceptions.py` | `logs/small/SG_n_i.log`, `logs/classification_small.txt` |
| Pairs whose search exceeded 10^8 nodes in the even-order runs ("HARD", two pairs, k = 23 in `[24,9]` and `[24,15]`) have a transversal, found and verified by CP-SAT | `resolve_hard.py`, `cpsat_pair.py` (OR-Tools) | `logs/hard_resolved.txt` |
| Prop 1.4, k = 4 (quadrangle criterion + no intercalate => transversal) | `k4_quadrangle.c`, `k4_unionfind.c` | `logs/k4_lemma.log` |
| Cross-check of `snev.c` against brute force (16 groups of order 4..12, all pairs) | `crosscheck.py` | `logs/crosscheck_n4_8.log`, `logs/crosscheck_n10_12.log` |
| Hand-built groups agree with GAP SmallGroups ids and |Aut| | `idgroups.py` (needs GAP) | `logs/idgroups.log` |
| Summary of every table in the paper | `make_tables.py` | `logs/SUMMARY.txt`, `tables.tex` |

## Files

- `snev.c` — the search. `./snev GROUPFILE k [part nparts]`. Environment: `NODELIMIT=N` enables the
  Hall–Paige shortcut for type-E1 pairs after N search nodes (used only for even orders);
  `COUNTONLY=1` prints orbit counts only.
- `groups.py` — hand-built groups (semidirect products, Heisenberg group, controls) and their
  automorphism groups; writes `NAME.grp`.
- `export_groups.g`, `export_all.g`, `export_odd.g` — GAP 4.12 scripts that export SmallGroups
  tables (`gapgrp/SG_n_i.grp`).
- `run_full.sh`, `run_even.sh`, `run_partial.py` — the runs (two processes per k).
- `crosscheck.py`, `classify_exceptions.py`, `idgroups.py`, `k3_lemma.py`, `make_tables.py`.
- `scripts/quick_check.sh` — rebuilds `snev` and re-runs a sample (all k for order 21, several k
  for order 27 and 39, the brute-force cross-checks for order <= 8) against the stored logs.
  A few minutes.

Group file format: n; the n x n table (element 0 is the identity); the inverses; the number m of
automorphism generators and m permutations; then |Aut G|, |Z(G)|, the number of group generators and
the generators.

## Lean formalisation (`lean/`)

```
cd lean
lake exe cache get && lake build && lake env lean Check.lean
```
`Segre/SnevilySubsquare.lean` defines `SnevilySub.HasTransversal A B` (a finset of cells of `A ×ˢ B`
of size `#A = #B` on which both projections and the product are injective) and proves: the isotopy and
inversion symmetries (`hasTransversal_isotope_iff`, `hasTransversal_translate_iff`,
`hasTransversal_inv_iff`), the quadrangle criterion and the absence of intercalates in odd order
(`quadrangle`, `no_intercalate`), every 3x3 Latin array has a transversal (`latin3`,
`hasTransversal_card_three`), Proposition 1.4 for k <= 3 and k >= n-1 (`hasTransversal_of_small`),
and the Akbari–Alipour family E2 (`prod_univ_eq_one_of_sq`, `not_hasTransversal_E2`). Not formalised:
the case k = 4 (computer enumeration), the family E1 (Hall–Paige theorem) and the exhaustive searches.

## Reproducing everything

```
gcc -O3 -march=native -o snev snev.c
./run_full.sh G21; ./run_full.sh G27a; ./run_full.sh G27b   # about 1 h on 2 cores
./run_even.sh                                               # groups of order <= 24
python3 run_partial.py 3e8                                  # odd orders 39..99
python3 classify_exceptions.py $(ls gapgrp/SG_*.grp | sort -t_ -k2,2n -k3,3n | awk -F_ '$2<=24') > logs/classification_small.txt
python3 make_tables.py
```

In the even-order runs (`NODELIMIT` set) a pair that is not of type E1 and whose search exceeds
`HARDLIMIT` (default 10^8) nodes is printed as `HARD` instead of being decided; `resolve_hard.py`
decides those pairs with CP-SAT and verifies the transversal it returns. The k = 23 entry of
`logs/small/SG_24_9.log` was re-run with the final build (the first run, with an earlier build without
the HARD limit, was stopped after it stalled on that single pair) and spliced into the log.

Logs were produced on a 2-core Linux container (gcc, -O3). Some early k values of `G21`/`G27a` were
run with an earlier build of `snev.c` that lacked the most-constrained-row fallback of the
transversal search; the fallback changes only search times and node counts, not which pairs are
checked or the outcome (the quick check reproduces the stored `checked` and `fails` counts).

## Licence
Code and data: CC BY 4.0.
