# VERIFICATION — PaperSnevily

Paper: "Transversals in subsquares of small group tables: Snevily's problem for non-abelian
groups of odd order", final version 2026-12-07.
This file is the per-paper verification record (the layer record, layers 1–15, and the
computational re-derivation). Every number here has a command or a log behind it in this directory.

## 1. Pin and build

| item | value |
|---|---|
| Lean tree | `lean/` in this directory; git repository, commit `b4bf0c7ef07852913d6df9f77ef6e4558c876c63` |
| toolchain | `leanprover/lean4:v4.25.0` |
| Mathlib | `v4.25.0`, commit `1ccd71f89cbbd82ae7d097723ce1722ca7b01c33` |
| build | `lake exe cache get && lake build` → **1114 jobs, exit 0** (verified twice on jack: a full rebuild of the four modules in the development copy, and a fresh unpack of this deposit — 1 114 jobs in 10 s once the Mathlib cache is in place) |
| file check | `lake env lean Check.lean` → exit 0; the module itself builds in ≈ 7 s |
| `sorry` | `grep -n "sorry\|admit\|native_decide\|^axiom" Snevily/*.lean` → no hits (the gate's forbidden-token list is wider and also clean) |
| declarations | 42 top-level in namespace `SnevilySub`: 21 in `Snevily/SnevilySubsquare.lean` (one private helper), 2 in `Snevily/Bridge.lean`, 3 in `Snevily/General.lean`, 16 in `Snevily/K4.lean`; nineteen are in the gate's REQUIRED list |
| source hashes | `SnevilySubsquare.lean` `59ad49cf1a266c1e90cd87fe3678f6e4420f0bf59873924a11f53a692f77b452`; `General.lean` `0bc42b586377b9875181c5f6f94f406e8f45aa8aef91e840941ac3259c55baed`; `K4.lean` `3fc481215f2f20a7f865abc24a4658e6a30bfe3540e08c642b02fa4daf3dca43`; `Bridge.lean` `ffd0b3d8f74b0ebe0ef2c5e9d186f1a95b78a5a5cec942811c5a23562fad04f1` |

The build prints one `linter.unusedSimpArgs` warning from `SnevilySubsquare.lean` (a redundant
`Prod.snd` in a `simp` call) and exits 0. It is a compiler linter warning, not the layer-7
unused-variable check; the author's proof is left byte-identical, so the warning is recorded
rather than edited away.

The tree shipped with the draft at `Segre/`; this version renames the module to `Snevily/`
(one `mv`, one `import` line, one lakefile target) and adds the layer-10 bridge. The proofs of
the original declarations are byte-identical to the supplied file apart from the
module comment; the file still has 561 lines.

Axioms printed by `Check.lean` (all fifteen headline statements):

```
hasTransversal_translate_iff  [propext, Classical.choice, Quot.sound]
hasTransversal_inv_iff        [propext, Classical.choice, Quot.sound]
quadrangle                    [propext]
no_intercalate                [propext, Classical.choice, Quot.sound]
hasTransversal_card_three     [propext, Classical.choice, Quot.sound]
hasTransversal_of_small       [propext, Classical.choice, Quot.sound]
not_hasTransversal_E2         [propext, Classical.choice, Quot.sound]
hasTransversal_isotope_iff    [propext, Classical.choice, Quot.sound]
latin3                        [propext, Classical.choice, Quot.sound]
prod_univ_eq_one_of_sq        [propext, Classical.choice, Quot.sound]
hasTransversal_iff_bij        [propext, Classical.choice, Quot.sound]   (bridge)
hasTransversal_map_iff        [propext, Classical.choice, Quot.sound]
not_hasTransversal_E2_general [propext, Classical.choice, Quot.sound]
quadrat_mul                   [propext]
k4_of_residue                 [propext, Classical.choice, Quot.sound]
hasTransversal_card_four_of_residue  [propext, Classical.choice, Quot.sound]
```

**Layers 1–9 (repo-level battery), re-run 2026-12-07 17:35 UTC on jack at tree HEAD `b4bf0c7`.**
The tree is the author's and ships without the house `gate.sh` and `tests/tamper.sh` harness; the
earlier run added them (harness commit `8941255`), and the battery was re-run after
`Snevily/General.lean` and `Snevily/K4.lean` were added: `~/leancheck/runall.sh snevily_final --fast`,
report `verification/battery/snevily_final_20261207_173505.md`, log beside it, statement audit in
`verification/battery/inventory_20261207_173505.md`. The run at `41f63e3` is kept beside them
(`…_050935.md`).

| layer | result |
|---|---|
| 1 gate | PASS (19 REQUIRED declarations, standard axioms only) |
| 2 tamper | 6/6 planted defects rejected |
| 4 conclusion mutations | 10/10 rejected (9 by the checker, 1 at the heartbeat limit), 0 survived |
| 5 contradiction probe | 0 contradictory, 30 probed ok, 2 hypothesis-free |
| 6 hypothesis ablation | 57 hypotheses NEEDED, 0 unused, 0 skipped, 0 bad controls |
| 7 unused-variable linter | 0 warnings in 4 files (library); scratch 0 |
| 8 satisfiability | 0 obligations, 0 unresolved |
| 9 definition-bridge inventory | 10 notions, all NO-BRIDGE by the heuristic |

Coverage limits, stated rather than glossed: the layer-4 generator produced ten mutants over the 32
statements the audit extracts (the rest are listed in the report as shapes it does not mutate);
layer 8 had no satisfiability obligation in this statement set; and the layer-9 heuristic marks every
notion NO-BRIDGE because it does not recognise an `↔` theorem as a bridge — the bridge is
`hasTransversal_iff_bij` (section 2 above), and the k = 4 statements are bridged to the paper's group
statements by `k4_of_residue` and `hasTransversal_card_four_of_residue` rather than by an `↔`.

## 2. Layer 10 — definition bridges

The paper defines a transversal as a bijection π : A → B with distinct products; the development
uses a finset of cells. `Snevily/Bridge.lean` proves

```lean
theorem hasTransversal_iff_bij {A B : Finset G} :
    HasTransversal A B ↔ HasTransversalBij A B
```

where `HasTransversalBij A B := ∃ π : A → B, Function.Bijective π ∧ Function.Injective (fun a => a * π a)`.
The bridge is compiled by the same `lake build` (1112 jobs) and depends on the same three axioms.
It is the only added declaration; no existing file was edited beyond the module rename.

## 3. Layer 11 — name and line anchors

Every Lean name in the paper resolves, and every anchor below is the **first line of a
top-level declaration** in the pinned tree.

| paper | declaration | anchor |
|---|---|---|
| `HasTransversal` definition | `SnevilySub.HasTransversal` | `Snevily/SnevilySubsquare.lean:42` |
| Lemma 3.1, isotopy | `hasTransversal_isotope_iff` | `Snevily/SnevilySubsquare.lean:92` |
| Lemma 3.1, translation | `hasTransversal_translate_iff` | `Snevily/SnevilySubsquare.lean:104` |
| Lemma 3.1, inversion | `hasTransversal_inv_iff` | `Snevily/SnevilySubsquare.lean:160` |
| Lemma 3.3, quadrangle | `quadrangle` | `Snevily/SnevilySubsquare.lean:173` |
| Lemma 3.3, no intercalate | `no_intercalate` | `Snevily/SnevilySubsquare.lean:195` |
| 3 × 3 Latin array | `latin3` | `Snevily/SnevilySubsquare.lean:263` |
| Prop. 1.4, k = 3 | `hasTransversal_card_three` | `Snevily/SnevilySubsquare.lean:316` |
| Prop. 1.4, k = 2 | `hasTransversal_card_two` | `Snevily/SnevilySubsquare.lean:346` |
| Prop. 1.4, k = n | `hasTransversal_univ` | `Snevily/SnevilySubsquare.lean:359` |
| Prop. 1.4, k = n − 1 | `hasTransversal_erase` | `Snevily/SnevilySubsquare.lean:384` |
| Prop. 1.4, assembled | `hasTransversal_of_small` | `Snevily/SnevilySubsquare.lean:421` |
| Lemma 3.2, product identity | `prod_univ_eq_one_of_sq` | `Snevily/SnevilySubsquare.lean:457` |
| Lemma 3.2, (E2) | `not_hasTransversal_E2` | `Snevily/SnevilySubsquare.lean:519` |
| bridge | `hasTransversal_iff_bij` | `Snevily/Bridge.lean:23` |
| Lemma 3.2, transport step | `hasTransversal_map_iff` | `Snevily/General.lean:27` |
| Lemma 3.2, commutativity of H | `mul_comm_of_sq_one` | `Snevily/General.lean:120` |
| Lemma 3.2, (E2) in a general group | `not_hasTransversal_E2_general` | `Snevily/General.lean:133` |
| k = 4, array predicates | `HasTrav`, `Quadrat`, `HasIntercalate`, `RowsInj`, `ColsInj` | `Snevily/K4.lean:38`–`54` |
| k = 4, the finite statement | `Residue` | `Snevily/K4.lean:105` |
| k = 4, transport to arbitrary types | `k4_of_residue` | `Snevily/K4.lean:111` |
| k = 4, group subsquares satisfy the criterion | `quadrat_mul` | `Snevily/K4.lean:142` |
| Prop. 1.4, k = 4 (from `Residue`) | `hasTransversal_card_four_of_residue` | `Snevily/K4.lean:158` |

Checked mechanically: every backticked identifier occurs in the tree, every `File:line` is a
declaration line, and the ```lean block of §5 is a verbatim extract (checked by
`check_paper_format.py`).

## 4. Layer 12 — prose versus code

The row-by-row record is `STATEMENT_SHEET.md`: the frozen claim sheet's seventeen rows in the final
paper's numbering, each against the Lean declaration, the computation or the citation that supports
it, with the claims that are deliberately weaker than a possible formalisation (k ≤ 4 in the paper
versus k ≤ 3 in Lean, (E2) for G = H, (E1) not formalised, the computations not formalised). The prose
is read against the programs in §8 and against the Lean statements in §6; the three reviews checked
the same questions independently (`REVIEW_TRIAGE.md`), and the novelty claims were gated before any
formalisation (`GATE.md`, `SCOUT.md`).

## 5. Layer 13 — blind re-formalisation

- **Blind text**: `work/blind_input.txt`, the paper's ten statements (S1)–(S10) with no Lean
  names, no file names and no reference to the development.
- **Blind writer**: `claude-fable-5-2` (a model that wrote neither the paper nor either complete
  review), output `verification/BLIND_writer_raw.md`; its Lean file is `verification/Blind.lean`
  (10 `theorem blind_N … := by sorry`, its own `Blind.HasTransversal` definition).
- **Pairing** (made here, from the paper's own statement table):

| blind | paper | real declaration |
|---|---|---|
| blind_1 | Lemma 3.1 | `hasTransversal_isotope_iff`, `hasTransversal_translate_iff`, `hasTransversal_inv_iff` |
| blind_2 | Lemma 3.3, no intercalate | `no_intercalate` |
| blind_3 | Lemma 3.3, quadrangle | `quadrangle` |
| blind_4 | 3 × 3 Latin array | `latin3` |
| blind_5 | Prop. 1.4, k = 3 | `hasTransversal_card_three` |
| blind_6 | Prop. 1.4, k = 2 | `hasTransversal_card_two` |
| blind_7 | Prop. 1.4, k = n, n − 1 | `hasTransversal_univ`, `hasTransversal_erase` |
| blind_8 | Prop. 1.4, assembled | `hasTransversal_of_small` |
| blind_9 | Lemma 3.2, product identity | `prod_univ_eq_one_of_sq` |
| blind_10 | Lemma 3.2, (E2) | `not_hasTransversal_E2` |

- **Comparison**: `verification/BlindCompare.lean`, compiled with `lake env lean`, exit 0. It
  restates the blind definitions and proves `SnevilySub.HasTransversal A B ↔ BlindHT A B` from
  the bridge, then proves each blind statement from the corresponding real theorem:
  `s1`, `s2`, `s3`, `s5`, `s7`, `s8` (the six that are not definitionally identical after the
  bridge). The remaining four (`blind_4`, `blind_6`, `blind_9`, `blind_10`) are the real
  statements verbatim after unfolding `HasTransversal` through the bridge.
- **Differences**: one, and it is safe — `quadrangle` is stated for arbitrary index types
  (ι, κ) while `blind_3` uses `Fin k`; the real statement is strictly more general, which is
  recorded as "Lean more general", not as a mismatch.
- **Leak check**: `grep -i "hasTransversal\|SnevilySub\|IFin\|Finset.image" work/blind_input.txt`
  → 0 hits.

## 6. Layer 14 — restatement audit

Each Lean declaration against the paper sentence it is meant to formalise.

| # | Lean declaration | paper statement | verdict |
|---|---|---|---|
| 1 | `hasTransversal_isotope_iff` | Lemma 3.1, first sentence, isotopy form | SAME (generalised to arbitrary bijections α, β, γ with α(x)β(y) = γ(xy)) |
| 2 | `hasTransversal_translate_iff` | Lemma 3.1, first pair | SAME |
| 3 | `hasTransversal_inv_iff` | Lemma 3.1, second pair | SAME |
| 4 | `quadrangle` | Lemma 3.3, first sentence | SAME, more general index types |
| 5 | `no_intercalate` | Lemma 3.3, second sentence | SAME (stated as "b₁ = b₂", the contrapositive of "no intercalate") |
| 6 | `latin3` | proof of Prop. 1.4, k = 3 | SAME statement, different proof (case analysis instead of the counting argument) |
| 7 | `hasTransversal_card_three` | Prop. 1.4, 3 × 3 for any group | SAME |
| 8 | `hasTransversal_card_two` | Prop. 1.4, k = 2, odd order | SAME |
| 9 | `hasTransversal_univ` | Prop. 1.4, k = n, odd order | SAME |
| 10 | `hasTransversal_erase` | Prop. 1.4, k = n − 1, odd order | SAME |
| 11 | `hasTransversal_of_small` | Prop. 1.4, k ≤ 3 or k ≥ n − 1 | NARROWER: the paper says k ≤ 4, the Lean statement k ≤ 3 (the paper says so in §1.2 and §5) |
| 12 | `prod_univ_eq_one_of_sq` | Lemma 3.2 proof, "Σ h = 0" | SAME for commutative groups with x² = 1 |
| 13 | `not_hasTransversal_E2` | Lemma 3.2, family (E2) | NARROWER: proved for G = H; the general pair is reduced by Lemma 3.1 outside Lean |
| 14 | `hasTransversal_iff_bij` | §2 definition of transversal | SAME (bridge) |
| 15 | `not_hasTransversal_E2_general` | Lemma 3.2, family (E2), general group | SAME — previously NARROWER (G = H only); the hypotheses are H ≤ G elementary abelian of order ≥ 4 and distinct a₁, a₂, b₁, b₂ with a₁a₂b₁b₂ = 1, exactly the paper's |
| 16 | `hasTransversal_map_iff` | not a paper statement; the transport step inside Lemma 3.2 | HELPER — the transversal property is preserved by an injective multiplicative map `K → G` |
| 17 | `mul_comm_of_sq_one` | not a paper statement; used to derive commutativity of H | HELPER |
| 18 | `quadrat_mul` | Lemma 3.3 applied to a group subsquare (the ratio step in the proof of Prop. 1.4) | SAME, for `Fin 4`-indexed subsquares |
| 19 | `Residue` | the finite statement inside the proof of Prop. 1.4 at k = 4 | RECORDED, NOT PROVED — it is a hypothesis of everything below it; K1 (the enumeration) is its evidence |
| 20 | `k4_of_residue`, `hasTransversal_card_four_of_residue` | Prop. 1.4, k = 4 | NARROWER — conditional on `Residue`: given the finite statement, a 4 × 4 subsquare of a group without an intercalate has a transversal |

Not formalised at all: the (E1) family (Hall–Paige), the statement `Residue` itself (i.e. the k = 4
enumeration), the searches, and Theorem 1.6's classification.

## 7. Layer 15 — claims against the literature

Recorded in `SCOUT.md` §1–§3 and §5. Summary: the mathematical statements of Lemmas 3.1–3.3 and
of Proposition 1.4 (k ≤ 3, k ≥ n − 1) are classical; (E1) is Hall–Paige 1955, (E2)
Akbari–Alipour 2004, the abelian case Arsovski 2011. In Lean, the abelian Snevily conjecture is
proved in atlas-lean (`MathlibExt/Combinatorics/SnevilyTransversal.lean`, `conjecture_holds`) and
isotopy invariance for Latin squares in `formal-papers`
(`PaperLib/Combinatorics/LatinSquare/Order4.lean`, `Isotopic.hasTransversal_iff`). No prior
computation of transversals of subsquares of non-abelian group tables, and no prior verification
of Müyesser–Pokrovskiy Conjecture 7.1, was found.

## 8. Computational re-derivation

The independent program is `work/code/snev2.c` (written from scratch; it shares no code with
`snev.c`). It enumerates the Γ-orbits and the right-translation classes itself, applies the same
inversion skip rule, and searches each representative pair by depth-first search; **every
transversal it returns is verified cell by cell** (`verify()` in the same file).

| check | result |
|---|---|
| group tables (122 files) | associative, identity and inverses present; every automorphism generator a bijection and a homomorphism; stated \|Aut(G)\| equals the order of the generated group — `logs/grpcheck.txt` |
| orbit counts, G21/He₃/Z₉⋊Z₃, all k | reproduced by Burnside's lemma independently of any enumeration (`work/code/burnside.py`) |
| G21, all k | A-orbits, B-classes and checked counts of Table 3 reproduced exactly; 16 612 725 pairs, 0 failures; every transversal verified |
| He₃, all k | A-orbits, B-classes and checked counts of Table 4 reproduced exactly (3 460 411 779 pairs); 0 failures; every transversal verified |
| Z₉⋊Z₃, all k | A-orbits, B-classes and checked counts of Table 5 reproduced exactly (25 337 569 006 pairs); 0 failures; every transversal verified |
| k = 4 enumeration | re-derived: 10 707 573 intercalate-free canonical arrays, 576 without a transversal, 0 of those satisfy the quadrangle criterion (`work/code/k4enum.c`) |
| hard pairs | all 1 078 certificates in `logs/hard_resolved.txt` verified cell by cell: 1 076 odd-order (1 071 in the order-81 groups, 5 in [93,1]) and 2 even-order (k = 23 in [24,9] and [24,15]) — `work/code/verify_hard.py` |
| groups of order ≤ 24, all k | full re-run over 18 497 351 588 representative pairs: 230 failing, of which 214 decided by exhaustive search (139 (E1)-only, 59 both, 16 (E2)-only, 0 neither) and 16 classified directly (15 full-table (E1) pairs, one (E2) pair at k = 14 in [16,14]); aggregate 154 / 59 / 17 / 0, no sporadic failure |

Not re-run: the CP-SAT solver (its certificates were verified instead), the union–find
cross-check, and the timing claims.

## 9. Format gate

`check_paper_format.py PAPER.md --final --lean-tree lean --pdf papersnevily.pdf`: **1 failure, 1
warning**, 13 pages, 291-word abstract, 2 ```lean blocks verified verbatim against the tree at the
pin. The warning is the title not saying "in Lean 4". The failure is deliberate and is counted, not
hidden: the AI paragraph is the canonical text with the hand-check clause removed, because the author
has not confirmed a hand check of the numbered statements; the paper says instead what was checked
and by whom, and states that where a numbered result has no Lean formalisation the paper says so. The clause is a claim about what the author
did, so it is dropped rather than softened. This is the Paper-TIV4 precedent: if the author
confirms the check, the clause goes back and the checker passes unchanged.
