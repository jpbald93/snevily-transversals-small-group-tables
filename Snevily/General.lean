import Snevily.SnevilySubsquare

/-!
# Lemma 3.2 in an arbitrary group: the family (E2) away from `G = H`

`SnevilySub.not_hasTransversal_E2` proves that a pair of type (E2) has no transversal when the
ambient group is the elementary abelian `2`-group `H` itself. The paper's Lemma 3.2 is stated for
an arbitrary group `G`: for `x y : G` and an elementary abelian `2`-subgroup `H ≤ G` of order at
least four, with distinct `a₁ a₂ b₁ b₂ ∈ H` and `a₁a₂b₁b₂ = 1`, the subsquare
`x (H \ {a₁, a₂}) × (H \ {b₁, b₂}) y` has no transversal.

This file closes the gap by composing the `G = H` case with two transport steps:
`hasTransversal_map_iff` moves the transversal property across the injective multiplicative map
`H → G`, and `hasTransversal_translate_iff` undoes the left and right translations, which are an
isotopy in the sense of Lemma 3.1.
-/

open Finset Function

namespace SnevilySub

section transfer

variable {G : Type*} [Group G] [DecidableEq G]

/-- The transversal property is carried both ways by an injective multiplicative map. -/
theorem hasTransversal_map_iff {K : Type*} [Group K] [DecidableEq K] (f : K → G)
    (hf : Injective f) (hmul : ∀ x y, f (x * y) = f x * f y) (A B : Finset K) :
    HasTransversal (A.image f) (B.image f) ↔ HasTransversal A B := by
  have he : Injective (fun p : K × K => (f p.1, f p.2)) := by
    intro p q hp
    simp only [Prod.mk.injEq] at hp
    exact Prod.ext (hf hp.1) (hf hp.2)
  constructor
  · rintro ⟨T, hTsub, hTA, hTB, h1, h2, h3⟩
    let T' : Finset (K × K) := (A ×ˢ B).filter (fun p => (f p.1, f p.2) ∈ T)
    have hmem : ∀ p : K × K, p ∈ T' ↔ p ∈ A ×ˢ B ∧ (f p.1, f p.2) ∈ T := by
      intro p
      simp [T']
    have hsub : T' ⊆ A ×ˢ B := fun p hp => ((hmem p).1 hp).1
    have hmap : T'.map ⟨fun p : K × K => (f p.1, f p.2), he⟩ = T := by
      ext t
      simp only [mem_map, Embedding.coeFn_mk]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ((hmem p).1 hp).2
      · intro ht
        have hmemT := hTsub ht
        simp only [mem_product, mem_image] at hmemT
        obtain ⟨a, ha, hfa⟩ := hmemT.1
        obtain ⟨b, hb, hfb⟩ := hmemT.2
        refine ⟨(a, b), (hmem (a, b)).2 ⟨by simp [ha, hb], ?_⟩, ?_⟩
        · rw [hfa, hfb]; exact ht
        · rw [hfa, hfb]
    have hcard : #T' = #T := by rw [← hmap, card_map]
    have hAcard : #(A.image f) = #A := card_image_of_injective _ hf
    have hBcard : #(B.image f) = #B := card_image_of_injective _ hf
    refine ⟨T', hsub, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcard, ← hAcard]; exact hTA
    · rw [hcard, ← hBcard]; exact hTB
    · intro p hp q hq hpq
      exact he (h1 ((hmem p).1 hp).2 ((hmem q).1 hq).2 (by rw [hpq]))
    · intro p hp q hq hpq
      exact he (h2 ((hmem p).1 hp).2 ((hmem q).1 hq).2 (by rw [hpq]))
    · intro p hp q hq hpq
      have hpq' : f p.1 * f p.2 = f q.1 * f q.2 := by
        have h : p.1 * p.2 = q.1 * q.2 := hpq
        rw [← hmul p.1 p.2, ← hmul q.1 q.2, h]
      exact he (h3 ((hmem p).1 hp).2 ((hmem q).1 hq).2 hpq')
  · rintro ⟨T, hTsub, hTA, hTB, h1, h2, h3⟩
    let e : K × K ↪ G × G := ⟨fun p => (f p.1, f p.2), he⟩
    have hsub' : T.map e ⊆ A.image f ×ˢ B.image f := by
      intro p hp
      simp only [mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hq' := hTsub hq
      simp only [mem_product] at hq' ⊢
      exact ⟨mem_image_of_mem f hq'.1, mem_image_of_mem f hq'.2⟩
    have hcardA : #(T.map e) = #(A.image f) := by
      rw [card_map, card_image_of_injective _ hf]; exact hTA
    have hcardB : #(T.map e) = #(B.image f) := by
      rw [card_map, card_image_of_injective _ hf]; exact hTB
    have hinj1 : Set.InjOn Prod.fst (T.map e : Set (G × G)) := by
      intro p hp q hq hpq
      simp only [mem_coe, mem_map] at hp hq
      obtain ⟨p', hp', hpE⟩ := hp
      obtain ⟨q', hq', hqE⟩ := hq
      subst hpE
      subst hqE
      have hpq' : p'.1 = q'.1 := hf (by show f p'.1 = f q'.1; exact hpq)
      exact congrArg e (h1 hp' hq' hpq')
    have hinj2 : Set.InjOn Prod.snd (T.map e : Set (G × G)) := by
      intro p hp q hq hpq
      simp only [mem_coe, mem_map] at hp hq
      obtain ⟨p', hp', hpE⟩ := hp
      obtain ⟨q', hq', hqE⟩ := hq
      subst hpE
      subst hqE
      have hpq' : p'.2 = q'.2 := hf (by show f p'.2 = f q'.2; exact hpq)
      exact congrArg e (h2 hp' hq' hpq')
    have hinj3 : Set.InjOn (fun p : G × G => p.1 * p.2) (T.map e : Set (G × G)) := by
      intro p hp q hq hpq
      simp only [mem_coe, mem_map] at hp hq
      obtain ⟨p', hp', hpE⟩ := hp
      obtain ⟨q', hq', hqE⟩ := hq
      subst hpE
      subst hqE
      have hpq1 : f p'.1 * f p'.2 = f q'.1 * f q'.2 := hpq
      have hpq2 : p'.1 * p'.2 = q'.1 * q'.2 := hf (by rw [hmul, hmul]; exact hpq1)
      exact congrArg e (h3 hp' hq' hpq2)
    exact ⟨T.map e, hsub', hcardA, hcardB, hinj1, hinj2, hinj3⟩

end transfer

section general

variable {G : Type*} [Group G] [DecidableEq G]

/-- In an elementary abelian `2`-group, any two elements commute. -/
theorem mul_comm_of_sq_one {K : Type*} [Group K] (h2 : ∀ x : K, x * x = 1) :
    ∀ a b : K, a * b = b * a := by
  intro a b
  have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_right (h2 a)
  have hb : b⁻¹ = b := inv_eq_of_mul_eq_one_right (h2 b)
  have hab : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right (h2 (a * b))
  calc a * b = (a * b)⁻¹ := hab.symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [ha, hb]

/-- **Lemma 3.2 (E2), general `G`**: for a group `G`, an elementary abelian `2`-subgroup `H ≤ G`
of order at least `4`, elements `x y : G` and distinct `a₁ a₂ b₁ b₂ ∈ H` with
`a₁ a₂ b₁ b₂ = 1`, the subsquare `x (H \ {a₁, a₂}) × (H \ {b₁, b₂}) y` has no transversal. -/
theorem not_hasTransversal_E2_general {H : Subgroup G} [Fintype H] [DecidableEq H]
    (h2 : ∀ h : H, h * h = 1) (h4 : 4 ≤ Fintype.card H)
    {x y : G} {a₁ a₂ b₁ b₂ : H} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hab : a₁ * a₂ * (b₁ * b₂) = 1) :
    ¬ HasTransversal ((univ \ {a₁, a₂}).image (fun h : H => x * (h : G)))
      ((univ \ {b₁, b₂}).image (fun h : H => (h : G) * y)) := by
  letI : CommGroup H := CommGroup.mk (mul_comm_of_sq_one h2)
  intro hT
  set S : Finset H := univ \ {a₁, a₂} with hSdef
  set T : Finset H := univ \ {b₁, b₂} with hTdef
  have hA : (S.image (Subgroup.subtype H)).image
        (fun z : G => x * (MulEquiv.refl G) z * 1) = S.image (fun h : H => x * (h : G)) := by
    rw [image_image]
    congr 1
    funext h
    simp
  have hB : (T.image (Subgroup.subtype H)).image
        (fun z : G => (1 : G)⁻¹ * (MulEquiv.refl G) z * y) = T.image (fun h : H => (h : G) * y) := by
    rw [image_image]
    congr 1
    funext h
    simp
  have hmain : HasTransversal (S.image (Subgroup.subtype H)) (T.image (Subgroup.subtype H)) :=
    (hasTransversal_translate_iff (A := S.image (Subgroup.subtype H))
      (B := T.image (Subgroup.subtype H)) x 1 y (MulEquiv.refl G)).mp (by rw [hA, hB]; exact hT)
  have hdown : HasTransversal S T :=
    (hasTransversal_map_iff (Subgroup.subtype H) Subtype.coe_injective
      (fun p q => Subgroup.coe_mul H p q) S T).mp hmain
  exact not_hasTransversal_E2 h2 h4 ha hb hab hdown

end general

end SnevilySub
