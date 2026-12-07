# Transversals in subsquares of small group tables

**Snevily's problem for non-abelian groups of odd order** — Josh Bald, 7 December 2026.

Snevily conjectured in 1999 that every k × k subsquare of the multiplication table of an abelian group of
odd order has a transversal (proved by Arsovski in 2011). Müyesser and Pokrovskiy (2025) characterised the
subsquares without transversals for sizes above an unspecified constant n₀. This paper settles the small
cases that this leaves open, by exhaustive search for every group of odd order below 39 and a partial
verification for the 17 non-abelian groups of odd order between 39 and 99, and by proving the cases k ≤ 4
and k ≥ n − 1 for every group of odd order.

## Contents

| path | what it is |
|---|---|
| `paper.pdf` | the paper (13 pp) |
| `paper.tex` | the typeset source of `paper.pdf` |
| `PAPER.md` | the working source the PDF is built from (`build_papersnevily.py`, not shipped) |
| `VERIFICATION.md` | the per-paper verification record: pin, build, layers 1–15, computational re-derivations |
| `GATE.md` | the gate declaration list and its record |
| `supplement/` | the search programs (C and Python), the group files, the logs and the k = 4 material |
| `Snevily/`, `Snevily.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lean 4 development |
| `gate.sh`, `tests/tamper.sh`, `Check.lean` | the verification harness |
| `Paper-Snevily-deposit.zip` | the self-verifying deposit: this tree, the paper, the verification records, the three reviews and the recomputation programs; unpack it and run `sha256sum -c SHA256SUMS` |

## Building and checking the Lean development

```sh
lake exe cache get && lake build          # 1114 jobs, exit 0
lake env lean Check.lean                  # prints the statements and their axioms
./gate.sh                                 # PASS: 19 REQUIRED declarations, standard axioms only
./tests/tamper.sh                         # all planted defects rejected
```

Toolchain `leanprover/lean4:v4.25.0`, Mathlib `v4.25.0` at `1ccd71f8`. `lake-manifest.json` pins the
Mathlib revision, so only the cache fetch needs the network.

## What is formalised, and what is not

Formalised in Lean 4, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only:

* Lemma 3.1 (invariance of the transversal property under isotopy, translation and inversion);
* Lemma 3.2, family (E2), for an **arbitrary** group;
* Lemma 3.3 (the quadrangle criterion, and that an intercalate blocks a transversal);
* Proposition 1.4 at k ≤ 3, at k ≥ n − 1, and at k = 4 everything except one explicitly stated finite
  lemma, `Residue` (`Snevily/K4.lean`), which the paper's enumeration is the evidence for.

Not formalised: the family (E1) (it rests on the Hall–Paige theorem, which is not in Mathlib), the
exhaustive searches behind Theorems 1.2, 1.3 and 1.6, and `Residue` itself. The paper says so in §1.2,
§5 and §8, and `VERIFICATION.md` records the layer-by-layer accounting.

## Licences

The paper is © 2026 Josh Bald, licensed CC BY 4.0. The Lean development and the programs are licensed
under the Apache License 2.0.

## Citation

See `CITATION.cff`.
