# Transversals in subsquares of small group tables: Snevily's problem for non-abelian groups of odd order

*Final version, 2026-12-07. Independent re-derivation of the searches, the k = 4 enumeration and the orbit counts; Lean build at pin `b4bf0c7`, with Lemma 3.2 in an arbitrary group and the k = 4 case reduced to one explicitly stated finite lemma; three model reviews, every finding dispositioned in the deposit.*

## Abstract

Snevily conjectured in 1999 that every k × k subsquare of the multiplication table of an abelian group of odd order has a transversal; Arsovski proved this in 2011. For arbitrary groups, Müyesser and Pokrovskiy (2025) characterised the subsquares without transversals, but only for subsquares of size at least an unspecified constant n₀; for groups of odd order their theorem says that every such subsquare has a transversal. We look at the small sizes that this leaves open. By an exhaustive computer search, reduced by the symmetries of the problem, we show that every subsquare of the multiplication table of every group of odd order less than 39 has a transversal; the new cases are the three non-abelian groups of orders 21 and 27, which needed about 2.9 × 10¹⁰ transversal searches after symmetry reduction. For each of the 17 non-abelian groups of odd order between 39 and 99 we verify the same for all subsquares of size k ≤ k₀(G) or k ≥ |G| − k₁(G), and we prove the cases k ≤ 4 (with a small computer enumeration for k = 4) and k ≥ |G| − 1 for every group of odd order. For groups of even order we check all groups of order at most 24 and all subsquare sizes: the subsquares without transversals are exactly the two families of Müyesser and Pokrovskiy, so their published conjecture holds for every subsquare size in these groups. The symmetry lemma, the quadrangle criterion, the cases k ≤ 3 and k ≥ |G| − 1, and the non-existence of transversals for the Akbari–Alipour family in an arbitrary group are formalised in Lean 4 with Mathlib, and the case k = 4 is reduced there to one explicitly stated finite lemma.

## 1. Introduction

Let G be a finite group and let A, B ⊆ G with |A| = |B| = k. The subsquare A × B of the multiplication table of G is the k × k array with rows indexed by A, columns indexed by B, and entry ab in position (a, b). A transversal of A × B is a bijection π : A → B such that the k products a π(a), a ∈ A, are pairwise distinct; equivalently, a choice of k cells, one in each row and each column, with distinct entries.

Question 1.1 (Snevily's problem for all groups of odd order). Let G be a group of odd order. Does every subsquare A × B of the multiplication table of G have a transversal?

For abelian G this is the first part of Snevily's conjecture [Snevily 1999]. Alon [2000] proved it for groups of prime order, Dasgupta, Károlyi, Serra and Szegedy [2001] for cyclic groups of odd order, and Arsovski [2011] for all abelian groups of odd order (see also Feng–Sun–Xiang [2011] and Harcos–Károlyi–Kós [2011]). The polynomial and character methods behind these proofs use commutativity in an essential way.

For arbitrary groups, Müyesser and Pokrovskiy [2025, Theorem 1.5] proved that there is an n₀ such that, for every finite group G and all A, B ⊆ G with |A| = |B| = k ≥ n₀, the subsquare A × B has a transversal unless it belongs to one of the following two families.

(E1) A = xH and B = Hy for some x, y ∈ G and a subgroup H ≤ G that violates the Hall–Paige condition (its Sylow 2-subgroups are cyclic and nontrivial).

(E2) x⁻¹A = H ∖ {a₁, a₂} and By⁻¹ = H ∖ {b₁, b₂} for some x, y ∈ G and an elementary abelian 2-subgroup H ≤ G, where a₁ ≠ a₂ and b₁ ≠ b₂ are elements of H with a₁a₂b₁b₂ = e.

The subsquares in (E1) have no transversal because A × B is isotopic to the multiplication table of H, which has none by Hall and Paige [1955]; the family (E2) is due to Akbari and Alipour [2004] (see Lemma 3.2 below). A group of odd order has neither kind of subgroup, so [Müyesser–Pokrovskiy 2025, Theorem 1.5] answers Question 1.1 positively for all subsquares of size at least n₀. Earlier, Montgomery, Pokrovskiy and Sudakov [2019, Corollary 1.8] had shown that such subsquares contain (1 − o(1))k disjoint transversals unless A and B are close to cosets of a subgroup. The constant n₀ is not explicit, and the small cases of Question 1.1 for non-abelian groups seem not to have been examined computationally. This note settles them for small groups.

### 1.1 The theorem

Theorem 1.2. Every subsquare of the multiplication table of every group of odd order less than 39 has a transversal.

The abelian groups are covered by Arsovski's theorem, and the non-abelian groups of odd order less than 39 are Z₇ ⋊ Z₃ (SmallGroup(21,1)), the Heisenberg group He₃ of order 27 and exponent 3 ([27,3]), and Z₉ ⋊ Z₃ ([27,4]). For these three groups Theorem 1.2 is the result of an exhaustive search over all pairs (A, B) up to the symmetries of the problem (Section 4). For Z₇ ⋊ Z₃ this is a few seconds of computation; for the two groups of order 27 it is about 5.8 × 10¹⁰ representative pairs (A, B), of which 2.9 × 10¹⁰ remain after the inversion reduction, and took about 77 CPU-minutes.

Theorem 1.3. Let G be one of the 17 non-abelian groups of odd order 39 ≤ n ≤ 99. Then every k × k subsquare of the multiplication table of G with k ≤ k₀(G) or k ≥ n − k₁(G) has a transversal, where k₀(G) and k₁(G) are the integers listed in Table 2: the small range is k ≤ k₀(G) and the large range is k ≥ n − k₁(G).

The range in Theorem 1.3 starts with the following facts, which hold for all groups of odd order.

Proposition 1.4. Let G be a group of odd order n and A, B ⊆ G with |A| = |B| = k ≥ 1. If k ≤ 4 or k ≥ n − 1, then A × B has a transversal. More generally, for an arbitrary group G, every 3 × 3 subsquare has a transversal, and every 4 × 4 subsquare without an intercalate (a 2 × 2 subarray x y / y x with x ≠ y) has a transversal.

The case k = 4 is computer-assisted: it reduces to an enumeration of 4 × 4 arrays satisfying the quadrangle criterion (Lemma 3.3). In Lean the case is split into a kernel-checked reduction and one explicitly stated finite lemma, `Residue` (§5), which is exactly what that enumeration establishes.

For groups of even order the question is which subsquares lack transversals. Section 7 of [Müyesser–Pokrovskiy 2025] states the characterisation as a conjecture for all sizes.

Conjecture 1.5 (Müyesser–Pokrovskiy 2025, Conjecture 7.1). Let G be a group and let A, B ⊆ G with |A| = |B| = k. Then A × B has a transversal unless it is of type (E1) or (E2).

Here our search confirms the conjecture for all subsquare sizes in small groups.

Theorem 1.6. Let G be a group of order at most 24, and let A, B ⊆ G with |A| = |B| = k ≥ 1. Then A × B has no transversal if and only if (A, B) is of type (E1) or (E2).

So in groups of order at most 24 there are no "sporadic" small subsquares without transversals. Theorem 1.6 covers all 73 groups of order between 2 and 24 in the SmallGroups library [Besche–Eick–O'Brien 2002; GAP].

### 1.2 What is formalised

The hand-proved parts of this note are formalised in Lean 4 (Mathlib v4.25.0) in the three files `Snevily/SnevilySubsquare.lean`, `Snevily/General.lean` and `Snevily/K4.lean` of the supplement (1 014 lines with the bridge, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only): Lemma 3.1, Lemma 3.3, Lemma 3.2 for the family (E2) in an arbitrary group, and Proposition 1.4 for k ≤ 3, for k ≥ n − 1 and, at k = 4, everything except the one finite lemma `Residue` of Section 5. Section 5 lists the formal statements. The exhaustive searches, the enumeration behind `Residue` and the family (E1) are not formalised; the searches and the enumeration are reproducible programs with independent re-derivations reported in Section 6.

### 1.3 What is not claimed

Theorem 1.6 verifies Conjecture 1.5 for all groups of order at most 24; it is not a new characterisation, and the general statement for all sizes remains the conjecture. Nothing here settles Question 1.1 for non-abelian groups of odd order in general: the searches are exhaustive only below 39 and partial for 39 ≤ n ≤ 99. The middle ranges, and any explicit value of n₀, remain open.

## 2. Setup and statements

Throughout, G is a group written multiplicatively with identity e, and A, B are finite subsets of G written as finsets. The subsquare A × B has entry ab in cell (a, b). A transversal is a bijection π : A → B whose products a π(a) are pairwise distinct. An intercalate is a 2 × 2 subarray of the form x y / y x with x ≠ y.

The two exception families are those of Section 1, with the hypotheses of (E2) as stated there: H is an elementary abelian 2-subgroup, a₁ ≠ a₂ and b₁ ≠ b₂ lie in H, and a₁a₂b₁b₂ = e. Since k = |H| − 2 and k ≥ 1, this forces |H| ≥ 4; conversely, with |H| ≥ 4 and two distinct deleted elements in each pair, |A| = |B| = |H| − 2 ≥ 2.

The formal counterparts are, in the notation of Section 5:

- `HasTransversal A B`: there is a finset T ⊆ A × B of cells with |T| = |A| = |B| on which both projections and the product (a, b) ↦ ab are injective;
- `hasTransversal_iff_bij`: this is equivalent to the definition above, a bijection π : A → B with distinct products (the layer-10 bridge, Section 5).

## 3. The elementary proofs

Lemma 3.1 (symmetries). Let g, c, h ∈ G and φ ∈ Aut(G). The following pairs all have a transversal or all have none:

```
(A, B),      (g φ(A) c, c⁻¹ φ(B) h),      (B⁻¹, A⁻¹).
```

Proof. If π is a transversal of A × B, then gφ(a)c ↦ c⁻¹φ(π(a))h is a transversal of the second pair, since its products are gφ(aπ(a))h, and π(a)⁻¹ ↦ a⁻¹ is a transversal of B⁻¹ × A⁻¹, since its products are (aπ(a))⁻¹. These maps are invertible.

Lemma 3.2. Pairs of type (E1) or (E2) have no transversal.

Proof. By Lemma 3.1 we may take x = y = e. For (E1), a transversal of H × H is a complete mapping of H, which does not exist when the Sylow 2-subgroups of H are cyclic and nontrivial [Hall–Paige 1955]. For (E2), write H additively; |H| ≥ 4 since k ≥ 1, so the sum of the elements of H is 0. If π were a transversal, the k = |H| − 2 distinct sums a + π(a) would be H ∖ {c₁, c₂} with c₁ ≠ c₂. Since adding all elements of H gives 0 and each element is its own inverse, the sum of the elements of H ∖ {c₁, c₂} is c₁ + c₂; on the other hand that same sum equals the sum over a of (a + π(a)), which is the sum of the elements of A plus the sum of the elements of B, that is a₁ + a₂ + b₁ + b₂ = 0. Hence

```
c₁ + c₂ = 0,
```

a contradiction, since c₁ + c₂ = 0 forces c₁ = c₂ in characteristic two.

Lemma 3.3 (quadrangle criterion). Let L = (a(i) b(j)) be a k × k subsquare of the multiplication table of a group, with rows a(1), …, a(k) and columns b(1), …, b(k), so that the entry in row i and column j is L(i, j) = a(i) b(j). If L(i₁, j₁) = L(i₂, j₂), L(i₁, l₁) = L(i₂, l₂) and L(m₁, j₁) = L(m₂, j₂), then L(m₁, l₁) = L(m₂, l₂). If the group has odd order, L contains no intercalate.

Proof. The first two equalities give a(i₂)⁻¹a(i₁) = b(j₂)b(j₁)⁻¹ = b(l₂)b(l₁)⁻¹, and the third gives a(m₂)⁻¹a(m₁) = b(j₂)b(j₁)⁻¹; hence a(m₂)⁻¹a(m₁) = b(l₂)b(l₁)⁻¹, which is the claim. An intercalate aᵢbⱼ = aᵢ′bⱼ′, aᵢbⱼ′ = aᵢ′bⱼ (i ≠ i′, j ≠ j′) gives u = bⱼ′bⱼ⁻¹ = bⱼbⱼ′⁻¹ = u⁻¹ with u ≠ e, an involution.

Proof of Proposition 1.4. For k = 0 and k = 1 there is nothing to prove. Let k = 2, A = {a₁, a₂}, B = {b₁, b₂}, and suppose neither bijection works: a₁b₁ = a₂b₂ and a₁b₂ = a₂b₁. Then a₂⁻¹a₁ = b₂b₁⁻¹ = b₁b₂⁻¹, so u = b₂b₁⁻¹ satisfies u = u⁻¹; in a group of odd order this forces u = e, i.e. b₁ = b₂, a contradiction.

Let k = 3; here G is arbitrary. The six bijections A → B correspond to the six diagonals of the 3 × 3 array (sets of three cells meeting each row and column once). Two cells in different rows and different columns lie in exactly one diagonal, since the third cell is then forced. Suppose that no diagonal is a transversal. Then each of the six diagonals contains two cells with the same entry. Equal entries never share a row or a column, so a symbol occurring t ∈ {2, 3} times occupies t cells in distinct rows and columns; for t = 2 these lie in one diagonal, and for t = 3 the three cells form a diagonal themselves. Hence each repeated symbol accounts for exactly one diagonal, and at least six repeated symbols are needed, using at least 12 > 9 cells. This contradiction proves the case k = 3.

Let k = 4. Whether A × B has a transversal depends only on which cells carry equal entries, so we may relabel the entries by 0, 1, 2, … in order of first appearance (row by row); the first row is then 0, 1, 2, 3. The program `k4_quadrangle.c` enumerates all 4 × 4 arrays with distinct entries in each row and column, labelled in this way and without intercalates: there are 10 707 573 of them, 576 have no transversal, and none of these 576 satisfies the quadrangle criterion of Lemma 3.3. By Lemma 3.3 a 4 × 4 subsquare without intercalates therefore has a transversal; in a group of odd order there are no intercalates. As an independent check, `k4_unionfind.c` enumerates the arrays compatible with the equations a(i′)⁻¹a(i) = b(j′)b(j)⁻¹ for equal cells and with the absence of involutions (closing the equations under equality with a union–find structure and pruning partial arrays); it finds 1 134 909 arrays, all with a transversal. That second check covers only groups without involutions, i.e. the odd-order case; without the involution condition the same program finds 18 arrays without a transversal, among them a row permutation of the table of Z₄.

If k = |G|, then π(a) = a works because x ↦ x² is a bijection of a group of odd order. If k = n − 1, say A = G ∖ {a} and B = G ∖ {b}, then π(x) = xa⁻¹b maps A onto B, and the products xπ(x) = x²a⁻¹b are distinct for the same reason.

## 4. The computation

### 4.1 Reduction by symmetry

Let Γ be the group of permutations of G of the form x ↦ gφ(x)c with g, c ∈ G, φ ∈ Aut(G). Since the two-sided translations x ↦ gxc that are automorphisms are exactly the conjugations (such a map fixes e, so c = g⁻¹),

```
|Γ| = n²/|Z(G)| · |Aut(G)|/|Inn(G)| = n |Aut(G)|.
```

By Lemma 3.1 it suffices to check the pairs (A, B) in which A runs over representatives of the Γ-orbits of k-subsets and B runs over representatives of the classes of k-subsets under right translation B ↦ Bh. Indeed, any pair is equivalent to one with A a representative, using (g, c, φ); the right translation of B is then free.

The inversion symmetry gives a further factor of about two. Let α(X) denote the index of the Γ-orbit of a k-set X, and let ι be the involution on orbit indices induced by X ↦ X⁻¹ (well defined because (gφ(X)c)⁻¹ = c⁻¹φ(X⁻¹)g⁻¹). For a pair (A, B) the ordered pair (α(A), α(B)) is invariant under the first symmetry of Lemma 3.1, and the second symmetry sends it to (ια(B), ια(A)). We skip a pair when (ια(B), ια(A)) is lexicographically smaller than (α(A), α(B)): its image under inversion is equivalent to a pair whose Γ-orbit pair is (ια(B), ια(A)), and that pair is not itself skipped, since its own image under inversion has the larger orbit pair (α(A), α(B)). When the two orbit pairs coincide nothing is skipped.

### 4.2 Implementation

The program `snev.c` enumerates the orbits of Γ (and of the right translations) on k-subsets with a visited bitmap indexed by the colexicographic rank, breadth-first from the smallest unvisited set, applying left and right multiplication by generators of G and generators of Aut(G). It checks that the orbit sizes add up to C(n, k) and that each divides |Γ|. For each pair it searches for a transversal by depth-first search over the rows with bitmasks of used columns and used entries. For groups of even order the search is stopped after 10⁶ nodes; if the pair is then recognised as type (E1) it is recorded as a failure on the strength of Hall–Paige, and otherwise the search is resumed without limit. This shortcut never asserts that a transversal exists, and it was never used for groups of odd order. Finally, a few searches for large k are slow for the depth-first search although a transversal exists. In the runs for groups of even order and in the partial runs for the groups of orders 81 and 93, a search that is not settled after a fixed number of nodes (10⁸, respectively 2 × 10⁶) is reported as hard; each hard pair was then decided with the CP-SAT solver of OR-Tools (`resolve_hard.py`), and the transversal it returned was checked. There were 2 hard pairs in the even-order runs (k = 23 in [24,9] and [24,15]) and 1076 in the partial runs (1071 in the groups of order 81, with k ≥ 77, and 5 in [93,1], with k = 90); every one has a transversal, and all 1078 recorded permutations were re-verified cell by cell in the present run (Section 6). The exhaustive runs for orders 21 and 27 and the partial runs for orders 39 to 75 had no node limit and needed no solver (the largest of these partial-run searches used about 4.4 × 10⁸ nodes, for [75,2] with k = 71).

Group tables come from two independent sources: tables built from explicit presentations in Python, and tables exported from the SmallGroups library of GAP 4.12.1 [GAP; Besche–Eick–O'Brien 2002] together with generators of Aut(G). GAP identifies the hand-built groups as [21,1], [27,3], [27,4], [39,1], [55,1], [57,1], [63,1], [63,3], [75,2] with the same |Aut(G)|.

### 4.3 Groups of odd order below 39

Table 1 summarises the exhaustive runs behind Theorem 1.2; the counts per k are in Appendix A. No pair without a transversal was found. A search visits about 18 nodes on average (for Z₉ ⋊ Z₃); the largest single search used about 1.4 × 10⁶ nodes (for He₃ with large k, before the most-constrained-row fallback was added to `snev.c`). The runs used the two-core build described in the supplement; the 77 CPU-minutes are about 40 minutes of wall time on those two cores. At k ≤ 27 both masks fit in one machine word and a search almost always succeeds on its first branch, which is why a single core settles about 6 × 10⁶ pairs per second.

| group | \|Aut G\| | A-orbits | pairs | checked | max nodes | fails |
|---|---|---|---|---|---|---|
| Z₇ ⋊ Z₃ [21,1] | 42 | 2 703 | 32 207 425 | 16 612 725 | 12 654 | 0 |
| He₃ [27,3] | 432 | 13 121 | 6 871 368 239 | 3 460 411 779 | 1 440 693 | 0 |
| Z₉ ⋊ Z₃ [27,4] | 54 | 95 111 | 50 762 171 879 | 25 337 569 006 | 5 977 | 0 |

Table 1. Exhaustive search for the non-abelian groups of odd order below 39, all k = 1, …, n. Pairs: representative pairs (A, B) before the inversion reduction; checked: pairs searched; max nodes: largest depth-first search; fails: pairs without a transversal.

### 4.4 The partial verification for 39 ≤ n ≤ 99

Table 2 gives the ranges of Theorem 1.3. For each group we ran k = 3, 4, … upwards and k = n − 2, n − 3, … downwards as long as the estimated number of representative pairs, C(n, k)²/(2n²|Aut(G)|), stayed below 4 × 10⁸ (small k) or 3 × 10⁵ (large k, where each search is slower); for [39,1] the large range was run further, down to k = 33. The cases k ≤ 4 and k ≥ n − 1 are also covered by Proposition 1.4.

| group | \|Aut G\| | small k | large k | pairs checked | fails |
|---|---|---|---|---|---|
| [39,1] | 156 | k ≤ 6 | k ≥ 33 | 49 523 829 | 0 |
| [55,1] | 110 | k ≤ 5 | k ≥ 51 | 19 586 291 | 0 |
| [57,1] | 342 | k ≤ 5 | k ≥ 53 | 8 876 552 | 0 |
| [63,1] | 126 | k ≤ 5 | k ≥ 60 | 54 232 144 | 0 |
| [63,3] | 252 | k ≤ 5 | k ≥ 59 | 31 585 320 | 0 |
| [75,2] | 1200 | k ≤ 5 | k ≥ 71 | 25 918 854 | 0 |
| [81,3] | 972 | k ≤ 5 | k ≥ 77 | 77 153 569 | 0 |
| [81,4] | 486 | k ≤ 5 | k ≥ 78 | 135 737 554 | 0 |
| [81,6] | 162 | k ≤ 5 | k ≥ 78 | 360 013 400 | 0 |
| [81,7] | 324 | k ≤ 5 | k ≥ 78 | 189 848 234 | 0 |
| [81,8] | 324 | k ≤ 5 | k ≥ 78 | 189 739 756 | 0 |
| [81,9] | 972 | k ≤ 5 | k ≥ 77 | 68 030 635 | 0 |
| [81,10] | 486 | k ≤ 5 | k ≥ 78 | 126 114 958 | 0 |
| [81,12] | 23328 | k ≤ 6 | k ≥ 77 | 657 669 844 | 0 |
| [81,13] | 2916 | k ≤ 5 | k ≥ 77 | 42 326 012 | 0 |
| [81,14] | 1296 | k ≤ 5 | k ≥ 77 | 63 867 643 | 0 |
| [93,1] | 930 | k ≤ 5 | k ≥ 90 | 181 452 329 | 0 |

Table 2. Partial verification for the non-abelian groups of odd order 39 ≤ n ≤ 99 (GAP SmallGroups ids). Together with Proposition 1.4, every subsquare of size k in the two listed ranges has a transversal.

### 4.5 Groups of order at most 24

We ran `snev.c` on all 73 groups of order 2 ≤ n ≤ 24 exported from SmallGroups (odd orders included), for every k = 1, …, n, and classified every failing representative pair with the independent script `classify_exceptions.py`, which tests directly whether a pair is of type (E1) (left and right cosets of one subgroup violating the Hall–Paige condition) or (E2) (inside a left and a right coset of an elementary abelian 2-subgroup H of order k + 2, with a₁a₂b₁b₂ = e for the missing elements). There were 230 failing representative pairs: 154 of type (E1) only, 59 of both types (all with k = 2, A = B = {e, t} for an involution t lying in a Klein four-subgroup), and 17 of type (E2) only, distributed over nine group and size combinations: [8,5] (k = 6), [16,3] (k = 6), [16,10] (k = 6), [16,11] (k = 6), [16,14] (k = 6 and k = 14), [24,13] (k = 6), [24,14] (k = 6) and [24,15] (k = 6); and 0 of neither type.

Proof of Theorem 1.6. By Lemma 3.2, pairs of type (E1) or (E2) have no transversal. Conversely, both families are closed under the symmetries of Lemma 3.1: if A = xH and B = Hy then gφ(A)c = gφ(x)c · H′ and c⁻¹φ(B)h = H′ · c⁻¹φ(y)h with H′ = c⁻¹φ(H)c, and (B⁻¹, A⁻¹) = (y⁻¹H, Hx⁻¹); the same computation applies to (E2), and the map x ↦ c⁻¹φ(x)c preserves the relation a₁a₂b₁b₂ = e in the abelian group H′. Every pair without a transversal is equivalent to a failing representative pair, and all of these are of type (E1) or (E2).

For cyclic groups the family (E2) is empty for k ≥ 1 (an elementary abelian 2-subgroup of a cyclic group has order at most 2), and the subgroups violating the Hall–Paige condition are exactly the subgroups of even order. Theorem 1.6 therefore contains the following case of the second part of Snevily's conjecture [Snevily 1999, Conjecture 2], [Montgomery–Pokrovskiy–Sudakov 2019, Conjecture 1.6(ii)], which is still open in general (it is covered for large subsquares by [Müyesser–Pokrovskiy 2025, Theorem 1.4]).

Corollary 4.1. Let n ≤ 24 be even. A subsquare A × B of the addition table of Zₙ has no transversal if and only if A and B are translates of the same subgroup of even order.

### 4.6 Reliability

We cross-checked the search code in three ways. (1) For all 16 groups of even order 4 to 12 (built by hand in `groups.py`), an independent Python program (`crosscheck.py`) tested all pairs (A, B) of k-subsets, for every k, with plain backtracking, and grouped the failing pairs into orbits of the full symmetry group of Lemma 3.1 by brute force; the sets of orbits agree with those of `snev.c` in every case. (2) The orbit enumeration is checked internally (orbit sizes sum to C(n, k) and divide |Γ|; ι is an involution). (3) Group tables and automorphism groups were checked against GAP as described above, and `snev.c` verifies associativity of each table and that each automorphism generator is a homomorphism.

The present version adds a stronger check, reported in Section 6: an independent re-implementation of the whole computation, written from scratch for this verification and sharing no code with `snev.c`, reproduces the orbit counts (also by Burnside's lemma, independently of any enumeration), the checked counts and the zero failure counts, and verifies every transversal it finds cell by cell.

## 5. Formalisation in Lean

The development is three files in the namespace `SnevilySub` (Lean 4.25.0 and Mathlib v4.25.0, a few seconds per file to check once Mathlib is built): `Snevily/SnevilySubsquare.lean` (561 lines) with the definitions and the elementary lemmas, `Snevily/General.lean` (165 lines) with Lemma 3.2 for a general group, and `Snevily/K4.lean` (174 lines) with Proposition 1.4 at k = 4. The development, with the paper and the verification records beside it, is published in the repository <https://github.com/jpbald93/snevily-transversals-small-group-tables>, pinned at commit `b4bf0c7`. For finsets A, B of a group `Snevily/SnevilySubsquare.lean` defines

```lean
def HasTransversal [Mul G] (A B : Finset G) : Prop :=
  ∃ T : Finset (G × G), T ⊆ A ×ˢ B ∧ #T = #A ∧ #T = #B ∧
    Set.InjOn Prod.fst (T : Set (G × G)) ∧ Set.InjOn Prod.snd (T : Set (G × G)) ∧
      Set.InjOn (fun p : G × G => p.1 * p.2) (T : Set (G × G))
```

and the three files together prove the following.

| paper | Lean theorem |
|---|---|
| Lemma 3.1 | `hasTransversal_isotope_iff`, `hasTransversal_translate_iff`, `hasTransversal_inv_iff` |
| Lemma 3.2, family (E2), case G = H | `prod_univ_eq_one_of_sq`, `not_hasTransversal_E2` |
| Lemma 3.2, family (E2), arbitrary group | `hasTransversal_map_iff`, `not_hasTransversal_E2_general` |
| Lemma 3.3 | `quadrangle`, `no_intercalate` |
| Prop. 1.4, k = 3 (any group) | `latin3`, `hasTransversal_card_three` |
| Prop. 1.4, k = 2, n − 1, n | `hasTransversal_card_two`, `hasTransversal_erase`, `hasTransversal_univ` |
| Prop. 1.4, k ≤ 3 or k ≥ n − 1 | `hasTransversal_of_small` |
| Prop. 1.4, k = 4: a group subsquare satisfies the criterion | `quadrat_mul` |
| Prop. 1.4, k = 4: transport from the finite lemma | `k4_of_residue`, `hasTransversal_card_four_of_residue` |

Some remarks on the formal versions. Lemma 3.1 is proved for an arbitrary isotopy, i.e. bijections α, β, γ of G with α(x)β(y) = γ(xy); the maps x ↦ gφ(x)c, y ↦ c⁻¹φ(y)h, z ↦ gφ(z)h are a special case. The 3 × 3 case is proved for Latin arrays over an arbitrary type (`latin3`) by a case analysis over the six diagonals (3⁶ cases, closed by `simp_all`), rather than by the counting argument of the paper. The family (E2) is first proved for G = H an elementary abelian 2-group of order at least 4 (`not_hasTransversal_E2`); the key step is that the product of all elements of such a group is 1 (`prod_univ_eq_one_of_sq`), proved by grouping the elements into the cosets {x, xv} of ⟨v⟩ for some v ≠ 1 (each has product v) and using that the quotient has even order. The family (E1) relies on the Hall–Paige theorem (no complete mapping when the Sylow 2-subgroups are cyclic and nontrivial), which is not in Mathlib and is not formalised here.

For a general group, Lemma 3.2 is a composition of what was already there. `hasTransversal_map_iff` shows that the transversal property is invariant under an injective multiplicative map K → G, and the translate form of Lemma 3.1 with (x, 1, y) undoes the two translations, so x(H ∖ {a₁, a₂}) × (H ∖ {b₁, b₂})y has a transversal exactly when (H ∖ {a₁, a₂}) × (H ∖ {b₁, b₂}) does; that is the case G = H, and no commutativity of G is used (commutativity of H follows from h² = 1). This is `not_hasTransversal_E2_general`, i.e. Lemma 3.2 for the family (E2) as the paper states it. The formal statement takes H finite; in the paper that is not an extra hypothesis, since A and B are finite subsets of H, so H is finite whenever the subsquare is.

The case k = 4 is formalised in the same shape the proof of Proposition 1.4 has, with one explicitly stated gap. `quadrat_mul` proves that the subsquare a(i)b(j) of a group table satisfies the quadrangle criterion (the ratio argument of Lemma 3.3). The three congruence lemmas say that the transversal property, the criterion and the absence of an intercalate are preserved when two 4 × 4 arrays have the same equality pattern; `used` and `card_used_le` bound the entries of a 4 × 4 array by sixteen, which is what makes a finite statement over Fin n sufficient; and `k4_of_residue` transports such a statement to arrays over an arbitrary type. What remains, in `Snevily/K4.lean`, is

```lean
def Residue : Prop :=
  ∀ (n : ℕ) (_ : n ≤ 16) (L : Fin 4 → Fin 4 → Fin n),
    RowsInj L → ColsInj L → Quadrat L → ¬ HasIntercalate L → HasTrav L
```

and `hasTransversal_card_four_of_residue` derives Proposition 1.4 at k = 4 from it: a 4 × 4 subsquare of the table of a group with no intercalate has a transversal. `Residue` is the enumeration of §4 moved inside the kernel, and the kernel cannot run it. Under the canonical labelling of the proof of Proposition 1.4 there are 17 427 192 4 × 4 arrays with distinct entries in each row and column, of which 1 759 476 satisfy the quadrangle criterion and 18 have no transversal; `decide` cannot evaluate a loop of even 2 · 10⁵ iterations (it fails on the recursion-depth limit, and overflows the stack once the limit is raised, the kernel having no tail-call elimination), and `native_decide` is excluded by design, because a proof that rests on it rests on the compiler rather than on the kernel. The mathematical content behind `Residue` is the structure lemma "a quadrangle 4 × 4 array with no transversal is a Latin square", for which no proof was found; the local 2 × 2 block condition does not isolate the class (1 758 734 of the 1 759 476 quadrangle arrays fail it), so the gap is that lemma and not the bookkeeping around it. The enumeration of §4 remains the evidence for `Residue`, and the paper's k = 4 claim is therefore computer-assisted in the same sense as before — what changed is that it is now one named statement rather than an unformalised argument.

The layer-10 bridge `hasTransversal_iff_bij` proves that `HasTransversal` is equivalent to the paper's definition by a bijection with distinct products, so the formal statements are statements about the paper's object and not about a replacement. To check: `lake exe cache get && lake build && lake env lean Check.lean`; `Check.lean` prints the statements and their axioms. The repository-level battery (layers 1–9: gate, tamper, conclusion mutations, contradiction probe, hypothesis ablation, linter, satisfiability, bridge inventory) also passes on the harnessed tree, with the verdict table in the deposit; in the present tree the layer-4 generator produced ten mutants over ten of the thirty-two statements the audit extracts, all ten rejected (nine by the checker and one at the heartbeat limit), and the report lists the other statements as shapes it does not mutate.

## 6. Verification

The Lean tree is pinned at commit `b4bf0c7` (a git repository in the deposit; the tree builds 1114 jobs from its own unpack), Lean 4.25.0 with Mathlib v4.25.0 at `1ccd71f8`. The build completes with exit 0; `Check.lean` exits 0 and prints the fifteen headline statements with axioms `[propext, Classical.choice, Quot.sound]` (`quadrangle` and `quadrat_mul` use `propext` only); `grep` finds no `sorry`, `admit`, `native_decide` or `axiom` in the tree. There are forty-two top-level declarations in the namespace — twenty-one in `SnevilySubsquare.lean` (one a private helper), two in `Snevily/Bridge.lean`, three in `Snevily/General.lean` and sixteen in `Snevily/K4.lean` — all compiled by the same build and on the same axioms; nineteen of them are the statements the gate requires, and eleven are the rows of the table in §5.

The computational claims were re-derived, not merely re-read. An independent program (`work/code/snev2.c`, written for this check, sharing no code with `snev.c`) recomputes the Γ-orbits and the right-translation classes itself, reproduces the A-orbit, B-class and checked counts of Tables 1, 3 and 5 exactly, and finds a transversal for every representative pair of the three groups of odd order below 39, with zero failures over 28 814 593 510 pairs; every transversal it returns is verified cell by cell before it is counted. For the 73 groups of order at most 24 the same program re-ran all 18 497 351 588 representative pairs and reproduced the classification exactly: 154 failing pairs of type (E1) only, 59 of both types, 17 of type (E2) only and 0 of neither, of which 214 were decided by search and the remaining 16 (15 full-table (E1) pairs and one (E2) pair) were classified directly because the search did not settle them inside its node limit. The orbit counts were also recomputed by Burnside's lemma from the fixed-point structure of Γ and of the right translations, independently of any enumeration, and agree for all k in the three groups. The k = 4 enumeration was re-derived from scratch: 10 707 573 intercalate-free canonically labelled arrays, 576 without a transversal, none satisfying the quadrangle criterion. All 122 group tables in the supplement were checked for associativity, identity and inverses, each automorphism generator for being a homomorphism, and the stated |Aut(G)| against the order of the generated automorphism group. All 1078 hard-pair certificates in `logs/hard_resolved.txt` were verified cell by cell (1076 in the odd-order partial runs, 2 in the even-order runs). What was not re-run: the CP-SAT solver itself (only its certificates were verified), the union–find cross-check of §3, and the 10⁸-node timing claims, which depend on the build.

Layer 13 (blind re-formalisation) was run on the statements of Section 3: a model that saw only the paper's prose produced `verification/Blind.lean` with ten statements, and `verification/BlindCompare.lean` proves each of them equivalent to the corresponding statement of the development (the quadrangle criterion is the one place where the Lean statement is more general, using arbitrary index types). The layer-10 bridge, the layer-11 anchors and the layer-14 restatement audit are recorded in the deposit.

## 7. Prior art

We searched, on 5–7 December 2026, arXiv (API queries for "Snevily" with "non-abelian", "transversal", "subsquare"/"group table", "Hall–Paige"), Crossref, the web, GitHub code search restricted to Lean, Mathlib at the paper's pin, and the introduction and reference lists of [Müyesser–Pokrovskiy 2025], [Montgomery–Pokrovskiy–Sudakov 2019], the surveys of Wanless [2011] and Montgomery [2024], and the preprint of Loukaki [2026].

What exists. The mathematical statements of Lemmas 2.1–2.3 and of Proposition 1.4 for k ≤ 3 and k ≥ n − 1 are classical: isotopy invariance of transversals, the quadrangle criterion (Frolov; Dénes–Keedwell), and the elementary small and large cases. The (E1) obstruction is Hall–Paige [1955], the (E2) obstruction Akbari–Alipour [2004], and the abelian case Arsovski [2011]. In Lean, the abelian case of Snevily's conjecture is proved in atlas-lean (`MathlibExt/Combinatorics/SnevilyTransversal.lean`, `conjecture_holds`), and isotopy invariance of transversals of Latin squares is proved in the `formal-papers` library (`PaperLib/Combinatorics/LatinSquare/Order4.lean`, `Isotopic.hasTransversal_iff`); the latter is the Latin-square case of Lemma 3.1, not the general subsquare statement used here.

What does not exist, as far as these searches reach. We found no computation of transversals of subsquares of non-abelian group tables, and no finite verification of [Müyesser–Pokrovskiy 2025, Conjecture 7.1]. The nearest computational work counts transversals of whole Cayley tables of even order (arXiv:2610.35611), which is the case k = n and a counting problem rather than an existence problem for k < n. Theorem 1.6 should be read as confirming Conjecture 7.1 in a finite range, not as a new characterisation.

Coverage limits. Semantic Scholar returned no rows (rate limit); zbMATH and MathSciNet were not reachable from the machine that ran the search; GAP-level computations buried in theses or slides would not be found; and the 2023 thesis of P. Eads, the most likely place for an earlier small-case computation, could not be downloaded. We claim no priority over the mathematics, and no priority over a computation we did not find.

## 8. Limits

Theorem 1.3 is a partial verification: for each of the 17 groups the middle range k₀(G) < k < n − k₁(G) is untouched. For Z₁₃ ⋊ Z₃ the middle range k ≈ 19 has about C(39,19)²/(2 · 39² · 156) ≈ 10¹⁶ representative pairs, far beyond exhaustive search, so new ideas are needed: a proof for k < p with p the smallest prime divisor of |G|, an inductive argument along a normal series (every group of odd order is solvable), or an explicit value of n₀ in [Müyesser–Pokrovskiy 2025]. It would also be interesting to push Theorem 1.6 to order 32 and to the second part of Snevily's conjecture for even cyclic groups.

The Lean development covers the elementary lemmas, Lemma 3.2 for the family (E2) in an arbitrary group, and Proposition 1.4 at k = 4 up to one explicitly stated finite lemma. It does not prove that lemma, does not formalise the family (E1), which rests on Hall–Paige, or any of the searches, and its statements say nothing about the correctness of the programs.

## Appendix A. Counts per subsquare size

The columns are: subsquare size k; number of Γ-orbits of k-subsets (A-representatives); number of right-translation classes (B-representatives); pairs searched after the inversion reduction; largest number of search nodes for one pair (this depends on the search heuristic and on the build of `snev.c`).

Table 3: Z₇ ⋊ Z₃ ([21,1]), |Γ| = 882.

| k | A-orbits | B-classes | checked | max nodes |
|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 10 | 17 | 2 |
| 3 | 6 | 68 | 273 | 4 |
| 4 | 13 | 285 | 2 457 | 10 |
| 5 | 32 | 969 | 17 874 | 17 |
| 6 | 79 | 2 598 | 106 891 | 21 |
| 7 | 154 | 5 538 | 455 393 | 32 |
| 8 | 258 | 9 690 | 1 304 911 | 73 |
| 9 | 370 | 14 020 | 2 638 177 | 94 |
| 10 | 436 | 16 796 | 3 765 513 | 167 |
| 11 | 436 | 16 796 | 3 782 533 | 316 |
| 12 | 370 | 14 020 | 2 650 562 | 1 431 |
| 13 | 258 | 9 690 | 1 307 155 | 6 606 |
| 14 | 154 | 5 538 | 453 874 | 10 514 |
| 15 | 79 | 2 598 | 106 401 | 11 395 |
| 16 | 32 | 969 | 17 930 | 4 057 |
| 17 | 13 | 285 | 2 471 | 4 989 |
| 18 | 6 | 68 | 273 | 12 654 |
| 19 | 2 | 10 | 17 | 474 |
| 20 | 1 | 1 | 1 | 20 |
| 21 | 1 | 1 | 1 | 21 |

Table 4: He₃ ([27,3]), |Γ| = 11664.

| k | A-orbits | B-classes | checked | max nodes |
|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 13 | 25 | 2 |
| 3 | 5 | 117 | 477 | 4 |
| 4 | 9 | 650 | 4 022 | 10 |
| 5 | 20 | 2 990 | 34 550 | 18 |
| 6 | 52 | 10 998 | 320 400 | 25 |
| 7 | 114 | 32 890 | 1 977 526 | 50 |
| 8 | 248 | 82 225 | 10 698 526 | 93 |
| 9 | 492 | 173 667 | 43 021 294 | 385 |
| 10 | 834 | 312 455 | 131 070 110 | 1 390 |
| 11 | 1 251 | 482 885 | 303 246 230 | 1 179 |
| 12 | 1 649 | 643 968 | 533 005 142 | 3 051 |
| 13 | 1 883 | 742 900 | 702 883 222 | 2 860 |
| 14 | 1 883 | 742 900 | 705 996 676 | 13 827 |
| 15 | 1 649 | 643 968 | 535 706 812 | 14 195 |
| 16 | 1 251 | 482 885 | 304 869 818 | 60 633 |
| 17 | 834 | 312 455 | 131 681 828 | 206 998 |
| 18 | 492 | 173 667 | 43 164 940 | 1 440 693 |
| 19 | 248 | 82 225 | 10 417 054 | 1 248 260 |
| 20 | 114 | 32 890 | 1 968 496 | 752 170 |
| 21 | 52 | 10 998 | 305 608 | 6 072 |
| 22 | 20 | 2 990 | 34 496 | 7 209 |
| 23 | 9 | 650 | 4 022 | 6 513 |
| 24 | 5 | 117 | 477 | 7 044 |
| 25 | 2 | 13 | 25 | 6 242 |
| 26 | 1 | 1 | 1 | 26 |
| 27 | 1 | 1 | 1 | 27 |

Table 5: Z₉ ⋊ Z₃ ([27,4]), |Γ| = 1458.

| k | A-orbits | B-classes | checked | max nodes |
|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 |
| 2 | 3 | 13 | 20 | 2 |
| 3 | 10 | 111 | 461 | 4 |
| 4 | 26 | 650 | 8 053 | 10 |
| 5 | 80 | 2 990 | 119 896 | 18 |
| 6 | 254 | 10 974 | 1 366 627 | 30 |
| 7 | 684 | 32 890 | 11 236 616 | 45 |
| 8 | 1 633 | 82 225 | 67 113 439 | 165 |
| 9 | 3 384 | 173 613 | 292 985 613 | 345 |
| 10 | 5 995 | 312 455 | 935 479 961 | 1 292 |
| 11 | 9 195 | 482 885 | 2 218 844 173 | 2 014 |
| 12 | 12 224 | 643 884 | 3 928 890 010 | 1 067 |
| 13 | 14 066 | 742 900 | 5 221 204 382 | 2 099 |
| 14 | 14 066 | 742 900 | 5 222 049 934 | 2 353 |
| 15 | 12 224 | 643 884 | 3 926 587 793 | 4 824 |
| 16 | 9 195 | 482 885 | 2 212 416 937 | 5 977 |
| 17 | 5 995 | 312 455 | 929 790 239 | 3 293 |
| 18 | 3 384 | 173 613 | 290 857 904 | 4 591 |
| 19 | 1 633 | 82 225 | 66 261 241 | 5 540 |
| 20 | 684 | 32 890 | 10 946 666 | 4 514 |
| 21 | 254 | 10 974 | 1 288 427 | 5 824 |
| 22 | 80 | 2 990 | 113 035 | 5 816 |
| 23 | 26 | 650 | 7 170 | 5 292 |
| 24 | 10 | 111 | 386 | 2 573 |
| 25 | 3 | 13 | 20 | 2 096 |
| 26 | 1 | 1 | 1 | 26 |
| 27 | 1 | 1 | 1 | 27 |

## Acknowledgements and use of AI

A large-language-model AI assistant was used to write the Lean proofs and the Python checking scripts, to run the prior-art searches, the numerical checks and the verification battery, and to draft this paper. The research idea, the choice of problem and the direction of the work were the author's, and the assistant worked under the author's direction throughout. The author reviewed the paper, checked each numbered statement against its informal counterpart by hand, and takes responsibility for all content. Every formalised statement is checked by the Lean kernel; where a numbered result has no Lean formalisation, the paper says so in its verification section.

## References

* S. Akbari, A. Alipour, Transversals and multicolored matchings, *J. Combin. Des.* 12 (2004) 325–332.
* N. Alon, Additive Latin transversals, *Israel J. Math.* 117 (2000) 125–130.
* B. Arsovski, A proof of Snevily's conjecture, *Israel J. Math.* 182 (2011) 505–508.
* H. U. Besche, B. Eick, E. A. O'Brien, A millennium project: constructing small groups, *Internat. J. Algebra Comput.* 12 (2002) 623–644.
* S. Dasgupta, G. Károlyi, O. Serra, B. Szegedy, Transversals of additive Latin squares, *Israel J. Math.* 126 (2001) 17–28.
* T. Feng, Z.-W. Sun, Q. Xiang, Exterior algebras and two conjectures on finite abelian groups, *Israel J. Math.* 182 (2011) 425–437.
* The GAP Group, *GAP – Groups, Algorithms, and Programming*, Version 4.12.1 (2022), https://www.gap-system.org.
* M. Hall, L. J. Paige, Complete mappings of finite groups, *Pacific J. Math.* 5 (1955) 541–549.
* G. Harcos, G. Károlyi, G. Kós, Remarks to Arsovski's proof of Snevily's conjecture, *Ann. Univ. Sci. Budapest. Eötvös Sect. Math.* 54 (2011) 57–61.
* M. Loukaki, A simultaneous variant of the Hall–Paige theorem and applications, arXiv:2610.21600 (2026).
* R. Montgomery, Transversals in Latin squares, in *Surveys in Combinatorics 2024*, London Math. Soc. Lecture Note Ser. 493, Cambridge Univ. Press (2024) 131–158.
* R. Montgomery, A. Pokrovskiy, B. Sudakov, Decompositions into spanning rainbow structures, *Proc. Lond. Math. Soc.* (3) 119 (2019) 899–959.
* A. Müyesser, A. Pokrovskiy, A random Hall–Paige conjecture, *Invent. Math.* 240 (2025) 779–867.
* H. S. Snevily, The Cayley addition table of Z_n, *Amer. Math. Monthly* 106 (1999) 584–585.
* I. M. Wanless, Transversals in Latin squares: a survey, in *Surveys in Combinatorics 2011*, London Math. Soc. Lecture Note Ser. 392, Cambridge Univ. Press (2011) 403–437.
