import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Transversals in subsquares of group tables: the elementary facts

Companion to the paper "Transversals in subsquares of small group tables: Snevily's problem for
non-abelian groups of odd order" (Paper N).

For finite subsets `A B` of a group `G`, the *subsquare* `A × B` of the multiplication table has
entry `a * b` in position `(a, b)`. A *transversal* is a set of cells, one in each row and each
column, with pairwise distinct entries. We encode it as a finset `T ⊆ A ×ˢ B` of cells with
`#T = #A = #B` on which both projections and the product map are injective.

Main results (numbering as in the paper):
* `hasTransversal_isotope_iff`, `hasTransversal_translate_iff`, `hasTransversal_inv_iff`:
  Lemma 2.1 (symmetries);
* `quadrangle`, `no_intercalate`: Lemma 2.3 (quadrangle criterion, no intercalates in odd order);
* `latin3`, `hasTransversal_card_three`: every `3 × 3` subsquare of any group has a transversal;
* `hasTransversal_card_two`, `hasTransversal_univ`, `hasTransversal_erase`,
  `hasTransversal_of_small`: Proposition 1.4 for `k ≤ 3` and `k ≥ n - 1`
  (the case `k = 4` is the computer enumeration of the paper and is not formalised);
* `prod_univ_eq_one_of_sq`, `not_hasTransversal_E2`: Lemma 2.2 for the family (E2)
  (Akbari–Alipour); the family (E1) rests on the Hall–Paige theorem, which is not formalised.
-/

open Finset Function

namespace SnevilySub

section defs

variable {G : Type*}

/-- The subsquare `A × B` of the multiplication table of `G` has a transversal. -/
def HasTransversal [Mul G] (A B : Finset G) : Prop :=
  ∃ T : Finset (G × G), T ⊆ A ×ˢ B ∧ #T = #A ∧ #T = #B ∧
    Set.InjOn Prod.fst (T : Set (G × G)) ∧ Set.InjOn Prod.snd (T : Set (G × G)) ∧
      Set.InjOn (fun p : G × G => p.1 * p.2) (T : Set (G × G))

end defs

section symmetries

variable {G : Type*} [Group G] [DecidableEq G]

omit [DecidableEq G] in
/-- Isotopy: if `α x * β y = γ (x * y)` for bijections `α β γ`, then `α(A) × β(B)` has a
transversal whenever `A × B` has one. -/
theorem HasTransversal.isotope {A B : Finset G} (α β γ : G ≃ G)
    (h : ∀ x y, α x * β y = γ (x * y)) (hT : HasTransversal A B) :
    HasTransversal (A.map α.toEmbedding) (B.map β.toEmbedding) := by
  obtain ⟨T, hTsub, hTA, hTB, h1, h2, h3⟩ := hT
  let e : G × G ≃ G × G := Equiv.prodCongr α β
  refine ⟨T.map e.toEmbedding, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_map_equiv] at hp
    have := hTsub hp
    simp only [mem_product] at this ⊢
    simp only [mem_map_equiv]
    exact ⟨by simpa [e] using this.1, by simpa [e] using this.2⟩
  · simp [hTA]
  · simp [hTB]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have : p'.1 = q'.1 := by simpa [e] using hpq
    rw [h1 hp' hq' this]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have : p'.2 = q'.2 := by simpa [e] using hpq
    rw [h2 hp' hq' this]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have : γ (p'.1 * p'.2) = γ (q'.1 * q'.2) := by
      simpa [e, h] using hpq
    rw [h3 hp' hq' (γ.injective this)]

omit [DecidableEq G] in
/-- Lemma 2.1, first part, in the general form of an isotopy. -/
theorem hasTransversal_isotope_iff {A B : Finset G} (α β γ : G ≃ G)
    (h : ∀ x y, α x * β y = γ (x * y)) :
    HasTransversal (A.map α.toEmbedding) (B.map β.toEmbedding) ↔ HasTransversal A B := by
  refine ⟨fun hT => ?_, fun hT => hT.isotope α β γ h⟩
  have h' : ∀ x y, α.symm x * β.symm y = γ.symm (x * y) := by
    intro x y
    apply γ.injective
    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have := hT.isotope α.symm β.symm γ.symm h'
  simpa [map_map] using this

/-- Lemma 2.1: `(A, B)` and `(g φ(A) c, c⁻¹ φ(B) h)` both have or both lack a transversal. -/
theorem hasTransversal_translate_iff {A B : Finset G} (g c h : G) (φ : G ≃* G) :
    HasTransversal (A.image (fun x => g * φ x * c)) (B.image (fun y => c⁻¹ * φ y * h)) ↔
      HasTransversal A B := by
  let α : G ≃ G := φ.toEquiv.trans ((Equiv.mulLeft g).trans (Equiv.mulRight c))
  let β : G ≃ G := φ.toEquiv.trans ((Equiv.mulLeft c⁻¹).trans (Equiv.mulRight h))
  let γ : G ≃ G := φ.toEquiv.trans ((Equiv.mulLeft g).trans (Equiv.mulRight h))
  have hα : A.image (fun x => g * φ x * c) = A.map α.toEmbedding := by
    rw [map_eq_image]; rfl
  have hβ : B.image (fun y => c⁻¹ * φ y * h) = B.map β.toEmbedding := by
    rw [map_eq_image]; rfl
  rw [hα, hβ]
  refine hasTransversal_isotope_iff α β γ ?_
  intro x y
  simp only [α, β, γ, Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, map_mul]
  group

/-- Lemma 2.1, second part: transposing and inverting. -/
theorem HasTransversal.inv {A B : Finset G} (hT : HasTransversal A B) :
    HasTransversal (B.image (·⁻¹)) (A.image (·⁻¹)) := by
  obtain ⟨T, hTsub, hTA, hTB, h1, h2, h3⟩ := hT
  let e : G × G ↪ G × G := ⟨fun p => (p.2⁻¹, p.1⁻¹), by
    intro p q hpq
    simp only [Prod.mk.injEq, inv_inj] at hpq
    exact Prod.ext hpq.2 hpq.1⟩
  refine ⟨T.map e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have := hTsub hq
    simp only [mem_product] at this
    simp only [mem_product, mem_image, e, Embedding.coeFn_mk]
    exact ⟨⟨q.2, this.2, rfl⟩, ⟨q.1, this.1, rfl⟩⟩
  · rw [card_map, card_image_of_injective _ inv_injective, hTB]
  · rw [card_map, card_image_of_injective _ inv_injective, hTA]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have : p'.2 = q'.2 := by simpa [e] using hpq
    rw [h2 hp' hq' this]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have : p'.1 = q'.1 := by simpa [e] using hpq
    rw [h1 hp' hq' this]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have : (p'.1 * p'.2)⁻¹ = (q'.1 * q'.2)⁻¹ := by
      simpa [e, mul_inv_rev] using hpq
    rw [h3 hp' hq' (inv_injective this)]

/-- Lemma 2.1: `(A, B)` and `(B⁻¹, A⁻¹)` both have or both lack a transversal. -/
theorem hasTransversal_inv_iff {A B : Finset G} :
    HasTransversal (B.image (·⁻¹)) (A.image (·⁻¹)) ↔ HasTransversal A B := by
  refine ⟨fun hT => ?_, fun hT => hT.inv⟩
  have := hT.inv
  simpa [image_image, comp_def] using this

end symmetries

section quadrangle

variable {G : Type*} [Group G]

/-- Lemma 2.3 (quadrangle criterion) for the subsquare with rows `a i` and columns `b j`. -/
theorem quadrangle {ι κ : Type*} (a : ι → G) (b : κ → G) {i₁ i₂ k₁ k₂ : ι} {j₁ j₂ l₁ l₂ : κ}
    (h₁ : a i₁ * b j₁ = a i₂ * b j₂) (h₂ : a i₁ * b l₁ = a i₂ * b l₂)
    (h₃ : a k₁ * b j₁ = a k₂ * b j₂) : a k₁ * b l₁ = a k₂ * b l₂ := by
  have e₁ : (a i₂)⁻¹ * a i₁ = b j₂ * (b j₁)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₁, mul_inv_cancel_right]
  have e₂ : (a i₂)⁻¹ * a i₁ = b l₂ * (b l₁)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₂, mul_inv_cancel_right]
  have e₃ : (a k₂)⁻¹ * a k₁ = b j₂ * (b j₁)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₃, mul_inv_cancel_right]
  have e₄ : (a k₂)⁻¹ * a k₁ = b l₂ * (b l₁)⁻¹ := by rw [e₃, ← e₁, e₂]
  rw [inv_mul_eq_iff_eq_mul] at e₄
  rw [e₄, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

/-- In a group of odd order, squaring is injective. -/
theorem sq_injective [Fintype G] (hodd : Odd (Fintype.card G)) : Injective (fun x : G => x ^ 2) := by
  have hc : (Nat.card G).Coprime 2 := by
    rw [Nat.card_eq_fintype_card, Nat.coprime_two_right]
    exact hodd
  exact (powCoprime hc).injective

/-- Lemma 2.3, second part: a subsquare of the table of a group of odd order has no
intercalate. -/
theorem no_intercalate [Fintype G] (hodd : Odd (Fintype.card G)) {a₁ a₂ b₁ b₂ : G}
    (h₁ : a₁ * b₁ = a₂ * b₂) (h₂ : a₁ * b₂ = a₂ * b₁) : b₁ = b₂ := by
  have e₁ : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₁, mul_inv_cancel_right]
  have e₂ : a₂⁻¹ * a₁ = b₁ * b₂⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₂, mul_inv_cancel_right]
  have hsq : (b₂ * b₁⁻¹) ^ 2 = (1 : G) ^ 2 := by
    rw [sq, one_pow]
    calc b₂ * b₁⁻¹ * (b₂ * b₁⁻¹) = b₂ * b₁⁻¹ * (b₁ * b₂⁻¹) := by rw [← e₁, e₂]
      _ = 1 := by group
  have := sq_injective hodd hsq
  rw [mul_inv_eq_one] at this
  exact this.symm

end quadrangle

section small

variable {G : Type*} [Group G] [DecidableEq G]

omit [DecidableEq G] in
/-- A transversal from enumerations `a`, `b` of `A`, `B` and a permutation `σ` such that the
products `a i * b (σ i)` are distinct. -/
theorem hasTransversal_of_fin {k : ℕ} (a b : Fin k ↪ G) (σ : Equiv.Perm (Fin k))
    (h : Injective (fun i => a i * b (σ i))) :
    HasTransversal (univ.map a) (univ.map b) := by
  let e : Fin k ↪ G × G :=
    ⟨fun i => (a i, b (σ i)), fun i j hij => a.injective (congrArg Prod.fst hij)⟩
  refine ⟨univ.map e, ?_, by simp, by simp, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_map, mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    simp [e]
  · intro p hp q hq hpq
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    have hij : i = j := a.injective (by simpa [e] using hpq)
    rw [hij]
  · intro p hp q hq hpq
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    have hij : i = j := σ.injective (b.injective (by simpa [e] using hpq))
    rw [hij]
  · intro p hp q hq hpq
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨i, rfl⟩ := hp
    obtain ⟨j, rfl⟩ := hq
    have hij : i = j := h (by simpa [e] using hpq)
    rw [hij]

omit [Group G] [DecidableEq G] in
/-- Every finset of size `k` is enumerated by an embedding of `Fin k`. -/
theorem exists_fin_embedding (A : Finset G) {k : ℕ} (hk : #A = k) :
    ∃ a : Fin k ↪ G, univ.map a = A := by
  subst hk
  let e := A.equivFin
  refine ⟨⟨fun i => (e.symm i : G), fun i j hij => e.symm.injective (Subtype.ext hij)⟩, ?_⟩
  ext x
  simp only [mem_map, mem_univ, true_and, Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · intro hx
    exact ⟨e ⟨x, hx⟩, by simp⟩

/-- Every `3 × 3` Latin array (distinct entries in each row and column) has a transversal. -/
theorem latin3 {α : Type*} (L : Fin 3 → Fin 3 → α) (hr : ∀ i, Injective (L i))
    (hc : ∀ j, Injective (fun i => L i j)) :
    ∃ σ : Equiv.Perm (Fin 3), Injective (fun i => L i (σ i)) := by
  by_contra hne
  push_neg at hne
  have key : ∀ σ : Equiv.Perm (Fin 3),
      L 0 (σ 0) = L 1 (σ 1) ∨ L 0 (σ 0) = L 2 (σ 2) ∨ L 1 (σ 1) = L 2 (σ 2) := by
    intro σ
    by_contra h
    push_neg at h
    obtain ⟨h01, h02, h12⟩ := h
    apply hne σ
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h12 | exact absurd hij.symm h12
  have k1 := key 1
  have k2 := key (Equiv.swap 1 2)
  have k3 := key (Equiv.swap 0 1)
  have k4 := key (Equiv.swap 0 2)
  have k5 := key (Equiv.swap 0 1 * Equiv.swap 1 2)
  have k6 := key (Equiv.swap 1 2 * Equiv.swap 0 1)
  simp only [Equiv.Perm.coe_one, id, Equiv.Perm.coe_mul, comp_apply, Equiv.swap_apply_def]
    at k1 k2 k3 k4 k5 k6
  simp (config := { decide := true }) only [if_true, if_false] at k1 k2 k3 k4 k5 k6
  have r : ∀ i j j', j ≠ j' → L i j ≠ L i j' := fun i j j' h e => h (hr i e)
  have c : ∀ j i i', i ≠ i' → L i j ≠ L i' j := fun j i i' h e => h (hc j e)
  have r01 := r 0 0 1 (by decide); have r02 := r 0 0 2 (by decide); have r12 := r 0 1 2 (by decide)
  have s01 := r 1 0 1 (by decide); have s02 := r 1 0 2 (by decide); have s12 := r 1 1 2 (by decide)
  have t01 := r 2 0 1 (by decide); have t02 := r 2 0 2 (by decide); have t12 := r 2 1 2 (by decide)
  have c01 := c 0 0 1 (by decide); have c02 := c 0 0 2 (by decide); have c12 := c 0 1 2 (by decide)
  have d01 := c 1 0 1 (by decide); have d02 := c 1 0 2 (by decide); have d12 := c 1 1 2 (by decide)
  have e01 := c 2 0 1 (by decide); have e02 := c 2 0 2 (by decide); have e12 := c 2 1 2 (by decide)
  clear key hne r c
  generalize L 0 0 = x00 at *
  generalize L 0 1 = x01 at *
  generalize L 0 2 = x02 at *
  generalize L 1 0 = x10 at *
  generalize L 1 1 = x11 at *
  generalize L 1 2 = x12 at *
  generalize L 2 0 = x20 at *
  generalize L 2 1 = x21 at *
  generalize L 2 2 = x22 at *
  rcases k1 with h1 | h1 | h1 <;> rcases k2 with h2 | h2 | h2 <;> rcases k3 with h3 | h3 | h3 <;>
    rcases k4 with h4 | h4 | h4 <;> rcases k5 with h5 | h5 | h5 <;> rcases k6 with h6 | h6 | h6 <;>
    simp_all

omit [DecidableEq G] in
/-- Proposition 1.4, `k = 3`: every `3 × 3` subsquare of the table of any group has a
transversal. -/
theorem hasTransversal_card_three {A B : Finset G} (hA : #A = 3) (hB : #B = 3) :
    HasTransversal A B := by
  obtain ⟨a, rfl⟩ := exists_fin_embedding A hA
  obtain ⟨b, rfl⟩ := exists_fin_embedding B hB
  obtain ⟨σ, hσ⟩ := latin3 (fun i j => a i * b j)
    (fun i x y h => b.injective (mul_left_cancel h))
    (fun j x y h => a.injective (mul_right_cancel h))
  exact hasTransversal_of_fin a b σ hσ

omit [DecidableEq G] in
theorem hasTransversal_card_le_one {A B : Finset G} {k : ℕ} (hk : k ≤ 1) (hA : #A = k)
    (hB : #B = k) : HasTransversal A B := by
  obtain ⟨a, rfl⟩ := exists_fin_embedding A hA
  obtain ⟨b, rfl⟩ := exists_fin_embedding B hB
  refine hasTransversal_of_fin a b 1 ?_
  intro i j _
  apply Fin.ext
  have := i.2; have := j.2
  omega

private theorem fin2_injective {α : Type*} {f : Fin 2 → α} (hf : f 0 ≠ f 1) : Injective f := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hf
  · exact absurd hij.symm hf
  · rfl

omit [DecidableEq G] in
/-- Proposition 1.4, `k = 2` (odd order). -/
theorem hasTransversal_card_two [Fintype G] (hodd : Odd (Fintype.card G)) {A B : Finset G}
    (hA : #A = 2) (hB : #B = 2) : HasTransversal A B := by
  obtain ⟨a, rfl⟩ := exists_fin_embedding A hA
  obtain ⟨b, rfl⟩ := exists_fin_embedding B hB
  by_cases h : a 0 * b 0 = a 1 * b 1
  · have h2 : a 0 * b 1 ≠ a 1 * b 0 := fun h2 =>
      absurd (b.injective (no_intercalate hodd h h2)) (by decide)
    refine hasTransversal_of_fin a b (Equiv.swap 0 1) (fin2_injective ?_)
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using h2
  · exact hasTransversal_of_fin a b 1 (fin2_injective (by simpa using h))

omit [DecidableEq G] in
/-- Proposition 1.4, `k = n` (odd order): the diagonal of the whole table is a transversal. -/
theorem hasTransversal_univ [Fintype G] (hodd : Odd (Fintype.card G)) :
    HasTransversal (univ : Finset G) univ := by
  let e : G ↪ G × G := ⟨fun x => (x, x), fun x y h => congrArg Prod.fst h⟩
  refine ⟨univ.map e, by intro p _; simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    have hxy : x = y := by simpa [e] using hpq
    rw [hxy]
  · intro p hp q hq hpq
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    have hxy : x = y := by simpa [e] using hpq
    rw [hxy]
  · intro p hp q hq hpq
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at hp hq
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    have hxy : x = y := sq_injective hodd (by simpa [e, sq] using hpq)
    rw [hxy]

/-- Proposition 1.4, `k = n - 1` (odd order): `x ↦ x a⁻¹ b` is a transversal of
`(G ∖ {a}) × (G ∖ {b})`. -/
theorem hasTransversal_erase [Fintype G] (hodd : Odd (Fintype.card G)) (a b : G) :
    HasTransversal (univ.erase a) (univ.erase b) := by
  let e : G ↪ G × G := ⟨fun x => (x, x * a⁻¹ * b), fun x y h => congrArg Prod.fst h⟩
  refine ⟨(univ.erase a).map e, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_map, mem_erase, mem_univ, and_true] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    simp only [e, Embedding.coeFn_mk, mem_product, mem_erase, mem_univ, and_true, ne_eq]
    refine ⟨hx, fun h => hx ?_⟩
    have : x * a⁻¹ = 1 := by simpa using h
    exact mul_inv_eq_one.1 this
  · rw [card_map, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _)]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨x, -, rfl⟩ := hp
    obtain ⟨y, -, rfl⟩ := hq
    have hxy : x = y := by simpa [e] using hpq
    rw [hxy]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨x, -, rfl⟩ := hp
    obtain ⟨y, -, rfl⟩ := hq
    have : x * a⁻¹ * b = y * a⁻¹ * b := by simpa [e] using hpq
    have hxy : x = y := by simpa using this
    rw [hxy]
  · intro p hp q hq hpq
    simp only [coe_map, Set.mem_image, mem_coe] at hp hq
    obtain ⟨x, -, rfl⟩ := hp
    obtain ⟨y, -, rfl⟩ := hq
    have h1 : x * (x * a⁻¹ * b) = y * (y * a⁻¹ * b) := by simpa [e] using hpq
    have h2 : x ^ 2 * (a⁻¹ * b) = y ^ 2 * (a⁻¹ * b) := by
      simpa only [sq, mul_assoc] using h1
    have hxy : x = y := sq_injective hodd (mul_right_cancel h2)
    rw [hxy]

/-- **Proposition 1.4** for `k ≤ 3` and `k ≥ n - 1`: in a group of odd order `n`, every
`k × k` subsquare with `k ≤ 3` or `k ≥ n - 1` has a transversal. -/
theorem hasTransversal_of_small [Fintype G] (hodd : Odd (Fintype.card G)) {A B : Finset G}
    (hAB : #A = #B) (hk : #A ≤ 3 ∨ Fintype.card G ≤ #A + 1) : HasTransversal A B := by
  rcases hk with hk | hk
  · rcases (by omega : #A ≤ 1 ∨ #A = 2 ∨ #A = 3) with h | h | h
    · exact hasTransversal_card_le_one h rfl hAB.symm
    · exact hasTransversal_card_two hodd h (hAB ▸ h)
    · exact hasTransversal_card_three h (hAB ▸ h)
  · have hAle : #A ≤ Fintype.card G := card_le_univ A
    have hBle : #B ≤ Fintype.card G := card_le_univ B
    rcases (by omega : #A = Fintype.card G ∨ #A + 1 = Fintype.card G) with h | h
    · have hA : A = univ := eq_univ_of_card A h
      have hB : B = univ := eq_univ_of_card B (hAB ▸ h)
      subst hA hB
      exact hasTransversal_univ hodd
    · have hAu : A ≠ univ := fun hu => by rw [hu, card_univ] at h; omega
      have hBu : B ≠ univ := fun hu => by rw [hu, card_univ] at hAB; omega
      obtain ⟨a, haA⟩ : ∃ a, a ∉ A := by
        by_contra hc; push_neg at hc; exact hAu (eq_univ_of_forall hc)
      obtain ⟨b, hbB⟩ : ∃ b, b ∉ B := by
        by_contra hc; push_neg at hc; exact hBu (eq_univ_of_forall hc)
      have hA : A = univ.erase a := by
        refine eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun h => haA (h ▸ hx), mem_univ _⟩) ?_
        rw [card_erase_of_mem (mem_univ _), card_univ]; omega
      have hB : B = univ.erase b := by
        refine eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨fun h => hbB (h ▸ hx), mem_univ _⟩) ?_
        rw [card_erase_of_mem (mem_univ _), card_univ]; omega
      rw [hA, hB]
      exact hasTransversal_erase hodd a b

end small

section E2

variable {H : Type*} [CommGroup H] [Fintype H]

/-- In an elementary abelian `2`-group of order at least `4` the product of all elements is `1`. -/
theorem prod_univ_eq_one_of_sq (h2 : ∀ x : H, x * x = 1) (h4 : 4 ≤ Fintype.card H) :
    ∏ x : H, x = 1 := by
  classical
  have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨v, hv⟩ := exists_ne (1 : H)
  have hv2 : orderOf v = 2 := orderOf_eq_prime (by rw [sq]; exact h2 v) hv
  set K := Subgroup.zpowers v with hK
  have memK : ∀ y, y ∈ K ↔ y = 1 ∨ y = v := by
    intro y
    constructor
    · intro hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      rw [← zpow_mod_orderOf, hv2]
      push_cast
      rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> simp [h]
    · rintro (h | h) <;> rw [h]
      · exact K.one_mem
      · exact Subgroup.mem_zpowers v
  have hvinv : v⁻¹ = v := inv_eq_of_mul_eq_one_right (h2 v)
  have fiber : ∀ x₀ : H,
      (univ.filter (fun y : H => (y : H ⧸ K) = (x₀ : H ⧸ K))) = {x₀, x₀ * v} := by
    intro x₀
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [QuotientGroup.eq, memK]
    constructor
    · rintro (h | h)
      · left; exact (inv_mul_eq_one.1 h)
      · right
        have : x₀ = y * v := by rw [← h, mul_inv_cancel_left]
        rw [this, mul_assoc, h2, mul_one]
    · rintro (rfl | rfl)
      · left; simp
      · right; rw [mul_inv_rev, hvinv, mul_assoc, inv_mul_cancel, mul_one]
  have hne : ∀ x₀ : H, x₀ ≠ x₀ * v := fun x₀ h => hv (by simpa using h.symm)
  have hfib : ∀ q : H ⧸ K, ∏ y ∈ univ.filter (fun y : H => (y : H ⧸ K) = q), y = v := by
    intro q
    obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective q
    rw [fiber x₀, prod_pair (hne x₀), ← mul_assoc, h2, one_mul]
  have htot : ∏ x : H, x = v ^ Fintype.card (H ⧸ K) := by
    rw [← prod_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (H ⧸ K)))
      (g := fun y : H => (y : H ⧸ K)) (fun _ _ => mem_univ _) (fun x => x)]
    rw [prod_congr rfl (fun q _ => hfib q), prod_const, card_univ]
  -- the quotient has even order
  have hcard : Nat.card H = Nat.card (H ⧸ K) * 2 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K, hK, Nat.card_zpowers, hv2]
  have hQ : 1 < Nat.card (H ⧸ K) := by
    rw [Nat.card_eq_fintype_card] at hcard; omega
  have : Nontrivial (H ⧸ K) := (Finite.one_lt_card_iff_nontrivial).1 hQ
  obtain ⟨q, hq⟩ := exists_ne (1 : H ⧸ K)
  have hq2 : orderOf q = 2 := by
    refine orderOf_eq_prime ?_ hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [sq, ← QuotientGroup.mk_mul, h2, QuotientGroup.mk_one]
  obtain ⟨m, hm⟩ := hq2 ▸ orderOf_dvd_natCard q
  rw [htot, ← Nat.card_eq_fintype_card, hm, pow_mul, sq, h2, one_pow]

variable [DecidableEq H]

/-- **Lemma 2.2 (E2)** (Akbari–Alipour): in an elementary abelian `2`-group `H` of order at least
`4`, the subsquare `(H ∖ {a₁, a₂}) × (H ∖ {b₁, b₂})` with `a₁ a₂ b₁ b₂ = 1` has no
transversal. -/
theorem not_hasTransversal_E2 (h2 : ∀ x : H, x * x = 1) (h4 : 4 ≤ Fintype.card H)
    {a₁ a₂ b₁ b₂ : H} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (hab : a₁ * a₂ * (b₁ * b₂) = 1) :
    ¬ HasTransversal (univ \ {a₁, a₂}) (univ \ {b₁, b₂}) := by
  rintro ⟨T, hsub, hTA, hTB, h1, h2', h3⟩
  have hinv : ∀ x : H, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h2 x)
  have hP := prod_univ_eq_one_of_sq h2 h4
  -- products over the complement of a pair
  have hcompl : ∀ c₁ c₂ : H, c₁ ≠ c₂ → ∏ x ∈ univ \ {c₁, c₂}, x = c₁ * c₂ := by
    intro c₁ c₂ hc
    have := prod_sdiff (f := fun x : H => x) (subset_univ ({c₁, c₂} : Finset H))
    rw [prod_pair hc, hP] at this
    calc ∏ x ∈ univ \ {c₁, c₂}, x = (c₁ * c₂)⁻¹ := eq_inv_of_mul_eq_one_left this
      _ = c₁ * c₂ := hinv _
  have hfst : T.image Prod.fst = univ \ {a₁, a₂} := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact (mem_product.1 (hsub hp)).1
    · rw [card_image_of_injOn h1, hTA]
  have hsnd : T.image Prod.snd = univ \ {b₁, b₂} := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact (mem_product.1 (hsub hp)).2
    · rw [card_image_of_injOn h2', hTB]
  set C := T.image (fun p : H × H => p.1 * p.2) with hC
  have hCcard : #C = Fintype.card H - 2 := by
    rw [hC, card_image_of_injOn h3, hTA, card_sdiff_of_subset (subset_univ _), card_univ,
      card_pair ha]
  have hcomp : #(univ \ C) = 2 := by
    rw [card_sdiff_of_subset (subset_univ C), card_univ, hCcard]; omega
  obtain ⟨c₁, c₂, hc, hCc⟩ := card_eq_two.1 hcomp
  have hCeq : C = univ \ {c₁, c₂} := by
    rw [← hCc, sdiff_sdiff_eq_self (subset_univ C)]
  have key : ∏ x ∈ C, x = (∏ x ∈ univ \ {a₁, a₂}, x) * ∏ x ∈ univ \ {b₁, b₂}, x := by
    rw [hC, prod_image (fun p hp q hq h => h3 hp hq h), prod_mul_distrib, ← hfst, ← hsnd,
      prod_image (fun p hp q hq h => h1 hp hq h), prod_image (fun p hp q hq h => h2' hp hq h)]
  rw [hCeq, hcompl c₁ c₂ hc, hcompl a₁ a₂ ha, hcompl b₁ b₂ hb, hab] at key
  have : c₁ = c₂⁻¹ := eq_inv_of_mul_eq_one_left key
  rw [hinv] at this
  exact hc this

end E2

end SnevilySub
