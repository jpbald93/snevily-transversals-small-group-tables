---
paper: PaperSnevily
gate_version: 1
claims_frozen_at: 2026-12-07T03:40:00Z
prior_art_started_at: 2026-12-07T03:40:00Z
prior_art_finished_at: 2026-12-07T04:20:00Z
decision_recorded_at: 2026-12-07
formalization_started_at: 2026-12-06T18:08:00Z
decision: GO
---

# GATE — PaperSnevily: prior-art gate

Paper: J. Bald, "Transversals in subsquares of small group tables: Snevily's problem for
non-abelian groups of odd order", draft v2, 6 Dec 2026 (9 pp). Supplement `snevily-small-groups-v2.zip`
(unpacked at `incoming/support/snevily-small-groups/`, 268 files, `sha256sum -c` clean).

Timing: **post-hoc for the Lean tree, pre-formalization for everything this run does.** The supplied
Lean file predates this gate (it shipped with the draft, 18:08 6 Dec). This run writes no new `.lean`
file before the gate: the layer-10/13 bridges are written only after the verdicts below are signed.
`formalization_started_at` records the supplied tree's timestamp, not ours, so the checker will
report `FORMALIZATION_PREDATES_GATE` — expected and disclosed here, not a reordering of this run.

## Claim sheet (frozen at `claims_frozen_at`)

Rows C1–C6 are the numbered results; rows L1–L9 are the Lean declarations that the paper's §4 table
advertises; rows K1–K6 are the computational claims that the paper states as facts (counts, orbit
reduction, classification). "Lean name" is the declaration the paper points at (`Check.lean`).

| id | claim (with hypotheses) | lean name | relies on |
|---|---|---|---|
| C1 | Theorem 1.2. For every finite group G of odd order n < 39 and all A,B ⊆ G with \|A\|=\|B\|, the subsquare A×B has a transversal. (Abelian case: Arsovski. New content: [21,1], [27,3], [27,4] by exhaustive search.) | — | search |
| C2 | Theorem 1.3. For each of the 17 non-abelian groups of odd order 39 ≤ n ≤ 99, every subsquare of size k ≤ k₀(G) or k ≥ n−k₁(G) (Table 2) has a transversal. | — | search, Tables |
| C3 | Proposition 1.4. G of odd order n, \|A\|=\|B\|=k: k ≤ 4 or k ≥ n−1 ⇒ transversal. Arbitrary G: every 3×3 subsquare has a transversal; every 4×4 subsquare without an intercalate has one. | `hasTransversal_of_small` (k≤3, k≥n−1), `hasTransversal_card_three` (3×3), k=4 and k=2 not in it | Lemmas 2.1, 2.3; k=4 enumeration |
| C4 | Theorem 1.5. For every group G of order ≤ 24 and A,B ⊆ G, \|A\|=\|B\|=k ≥ 1: A×B has no transversal iff (A,B) is of type (E1) or (E2). | — | search + classification |
| C5 | Corollary 3.1. n ≤ 24 even, addition table of Z_n: A×B has no transversal iff A and B are translates of the same subgroup of even order. | — | C4 + structure of cyclic groups |
| C6 | Lemma 2.2. Pairs of type (E1) have no transversal (Hall–Paige); pairs of type (E2) have none (Akbari–Alipour). | `not_hasTransversal_E2` (E2, reduced case); E1 not formalised | Hall–Paige 1955; AA 2004 |
| L1 | Lemma 2.1 first part, isotopy form: if α,β,γ are bijections of G with α(x)β(y)=γ(xy), then A×B has a transversal iff α(A)×β(B) does. | `hasTransversal_isotope_iff` | `HasTransversal` |
| L2 | Lemma 2.1, translation form: (A,B) and (gφ(A)c, c⁻¹φ(B)h) both have or both lack a transversal, g,c,h ∈ G, φ ∈ Aut(G). | `hasTransversal_translate_iff` | L1 |
| L3 | Lemma 2.1, inversion form: (A,B) and (B⁻¹,A⁻¹) both have or both lack a transversal. | `hasTransversal_inv_iff` | `HasTransversal` |
| L4 | Lemma 2.3 first part (quadrangle criterion): if L_{i₁j₁}=L_{i₂j₂}, L_{i₁l₁}=L_{i₂l₂}, L_{m₁j₁}=L_{m₂j₂} then L_{m₁l₁}=L_{m₂l₂}. | `quadrangle` | — |
| L5 | Lemma 2.3 second part: a subsquare of the table of a group of odd order has no intercalate. | `no_intercalate` | `sq_injective` |
| L6 | 3×3 case: every 3×3 Latin array (injective rows and columns) has a transversal; hence every 3×3 subsquare of any group table does. | `latin3`, `hasTransversal_card_three` | `hasTransversal_of_fin` |
| L7 | Prop 1.4, k = 2 (odd order): every 2×2 subsquare has a transversal. | `hasTransversal_card_two` | L5 |
| L8 | Prop 1.4, k = n and k = n−1 (odd order): the whole table and every (n−1)×(n−1) subsquare have a transversal. | `hasTransversal_univ`, `hasTransversal_erase` | `sq_injective` |
| L9 | Prop 1.4 assembled: odd order, \|A\|=\|B\|, k ≤ 3 or k ≥ n−1 ⇒ transversal. | `hasTransversal_of_small` | L6–L8 |
| L10 | E2 product identity: in an elementary abelian 2-group of order ≥ 4, the product of all elements is 1. | `prod_univ_eq_one_of_sq` | — |
| K1 | k=4 enumeration: 10 707 573 canonically labelled 4×4 Latin arrays without intercalate; 576 have no transversal; none of the 576 satisfies the quadrangle criterion. | — | `k4_quadrangle.c` |
| K2 | k=4 cross-check: union–find enumeration finds 1 134 909 arrays, all with a transversal; without the involution condition, 18 without. | — | `k4_unionfind.c` |
| K3 | Orbit reduction: Γ = {x ↦ gφ(x)c} has order n\|Aut G\|; orbit sizes sum to C(n,k) and divide \|Γ\|; inversion skip rule discards exactly one of each inverse pair. | — | `snev.c` |
| K4 | Table 1/3–5 counts: A-orbits, B-classes ("right-translation classes"), checked pairs, max nodes per group and k. | — | `snev.c` |
| K5 | Table 2 (Theorem 1.3): the 17 groups, ranges k₀,n−k₁, pairs checked, 0 fails. | — | `snev.c` |
| K6 | Even order: 230 failing representative pairs over the 73 groups of order 2..24; 154 (E1) only, 59 both, 17 (E2) only, 0 neither. 2 hard pairs decided by CP-SAT. | — | `snev.c`, `classify_exceptions.py` |
| K7 | Reliability: crosscheck.py agrees with snev.c on the 16 hand-built groups of even order 4..12, all pairs; group tables and Aut groups agree with GAP. | — | `crosscheck.py`, `idgroups.py` |

## Verdicts

Locator = paper/repo + the query or the declaration actually read. Full evidence log in `SCOUT.md`.

| id | verdict | locator | consequence |
|---|---|---|---|
| C1 | `EXISTS-PARTIAL` | MP 2025 Thm 1.5 (k ≥ n₀ only, n₀ inexplicit); Arsovski 2011 (abelian); no computation for [21,1],[27,3],[27,4] found — see SCOUT §3 | mine to claim as a computation in the range n<39; must cite MP/Arsovski and must not claim the general odd-order case |
| C2 | `NONE-FOUND` | no prior partial verification of MP's conjecture for any non-abelian group found in the nine sources (SCOUT §0–§3) | mine |
| C3 | `EXISTS-PARTIAL` | k≤3: classical for Latin squares of order 3 (every 3×3 Latin square has a transversal; Wanless survey §2); k=4 with quadrangle criterion and k≥n−1: elementary, no earlier printed statement found | mine for the k=4 enumeration and the group-specific k≥n−1 argument; 3×3 must be presented as classical |
| C4 | `EXISTS-PARTIAL` | MP 2025 Conjecture 7.1 states exactly this for all n (conjecture); Thm 1.5 proves it for k ≥ n₀; no verification for n ≤ 24 found | mine as a finite verification of a published conjecture; must be framed as confirming Conjecture 7.1 in a range, never as a new characterisation |
| C5 | `EXISTS-PARTIAL` | Snevily 1999 Conj. 2 / MPS19 Conj. 1.6(ii) (open in general, "covered for large subsquares" MP Thm 1.4); case n ≤ 24 not found in print | mine for n ≤ 24; must cite the conjecture and MP Thm 1.4 |
| C6 | `EXISTS-FULL` | Hall–Paige 1955; Akbari–Alipour 2004 (E2) | not mine; cited tool, presented as such |
| L1–L3 | `EXISTS-FULL` | isotopy invariance of transversals is classical (Latin-square isotopy; Wanless survey); Lean: no Mathlib declaration found (SCOUT §1) | mathematics classical; the Lean proofs are ours, must not be claimed as new mathematics |
| L4–L5 | `EXISTS-FULL` | quadrangle criterion (Frolov; Dénes–Keedwell Thm 1.2.1); no-intercalate in odd order classical | cite; Lean proof ours |
| L6 | `EXISTS-FULL` | every 3×3 Latin square has a transversal (classical, e.g. Wanless survey; 12 squares of order 3) | cite; Lean proof ours |
| L7–L9 | `EXISTS-PARTIAL` | k=2 odd order and k≥n−1 are elementary; the specific Lean assembly found nowhere | ours as a Lean assembly only |
| L10 | `EXISTS-FULL` | product of all elements of a finite elementary abelian 2-group is 1 — standard (and a special case of Wilson's theorem for groups) | cite as standard; Lean proof ours |
| K1 | `NONE-FOUND` | no published enumeration of intercalate-free 4×4 Latin arrays with this count found | mine; re-derived this run |
| K2 | `NONE-FOUND` | same | mine |
| K3 | `NONE-FOUND` | the orbit reduction is the paper's own; |Γ| = n\|Aut G\| checked independently (Burnside) this run | mine |
| K4–K5 | `NONE-FOUND` | no prior tables of these counts | mine; partially re-derived |
| K6 | `NONE-FOUND` | no prior small-case check of MP's characterisation | mine; re-derived this run |
| K7 | `NONE-FOUND` | the paper's own cross-checks | mine; extended this run |

## Gaps of this search

- arXiv/journal searches are title/abstract-level plus full-text of the four closest papers (MP 2022/2025,
  MPS 2019, Loukaki 2026); a GAP-computation hidden in a thesis appendix could be missed.
- The 2023 UA Huntsville thesis of P. Eads (on transversals in Latin squares generated by groups) was
  located but only its abstract and cited theorem list were read; it is the most likely place for an
  earlier small-case computation.
- Lean sources: Mathlib at v4.25.0 (the paper's pin) plus GitHub `language:Lean` code search; AFP/HOL/Mizar
  were searched by term only.
- zbMATH/MathSciNet are not directly reachable from this computer; searches went through arXiv, Crossref,
  Semantic Scholar and general web search.

## Decision

**`GO`**, recorded 2026-12-07 once the searches above were closed (`SCOUT.md` §0–§4, run 03:40–04:20Z).
The frozen claim sheet is unchanged from `claims_frozen_at`.

- C6, L1–L6 and L10 are cited classical results — Hall–Paige 1955, Akbari–Alipour 2004, isotopy theory,
  the quadrangle criterion, every 3 × 3 Latin square — and the paper presents them as such.
- C1–C5 and K1–K7 are the paper's own contribution, with the ranges and caveats of the verdict table
  above; Theorem 1.6 is framed as verifying Müyesser–Pokrovskiy Conjecture 7.1 for |G| ≤ 24, never as a
  new characterisation.
- No first-ness language anywhere: the paper may say "we found no earlier computation", never "the first".
- The gaps of `SCOUT.md` §4 (Semantic Scholar rate limit, zbMATH/MathSciNet unreachable, the Eads thesis
  unverified) are disclosed in paper §7 and do not correspond to any located prior result; the paper's
  claims are scoped to what the searches found, and none of the verdicts rests on an unread source.
