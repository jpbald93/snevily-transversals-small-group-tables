import Snevily.SnevilySubsquare

/-!
# Layer-10 definition bridge for PaperSnevily

The paper defines a transversal of `A × B` as a *bijection* `π : A → B` whose products
`a * π a` are pairwise distinct.  The Lean development defines `HasTransversal A B` as a
finset of cells `T ⊆ A ×ˢ B` of size `#A = #B` on which both projections and the product
are injective.  This file proves the two definitions equivalent.
-/

open Finset

namespace SnevilySub

variable {G : Type*} [Group G] [DecidableEq G]

/-- The paper's definition: a bijection `π : A → B` with pairwise distinct products. -/
def HasTransversalBij (A B : Finset G) : Prop :=
  ∃ π : A → B, Function.Bijective π ∧ Function.Injective (fun a : A => (a : G) * (π a : G))

omit [DecidableEq G] in
theorem hasTransversal_iff_bij {A B : Finset G} :
    HasTransversal A B ↔ HasTransversalBij A B := by
  classical
  constructor
  · rintro ⟨T, hTsub, hTA, hTB, h1, h2, h3⟩
    have hfst : T.image Prod.fst = A := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        exact (mem_product.1 (hTsub hp)).1
      · rw [card_image_of_injOn h1, hTA]
    have hsnd : T.image Prod.snd = B := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        exact (mem_product.1 (hTsub hp)).2
      · rw [card_image_of_injOn h2, hTB]
    have hex : ∀ a : A, ∃ b : B, ((a : G), (b : G)) ∈ T := by
      intro a
      have ha : (a : G) ∈ T.image Prod.fst := by rw [hfst]; exact a.2
      obtain ⟨p, hp, hpp⟩ := mem_image.1 ha
      obtain ⟨a', b'⟩ := p
      simp only at hpp
      refine ⟨⟨b', ?_⟩, ?_⟩
      · have : b' ∈ T.image Prod.snd := mem_image.2 ⟨(a', b'), hp, rfl⟩
        rw [hsnd] at this; exact this
      · rw [← hpp]; exact hp
    let π : A → B := fun a => (hex a).choose
    have hπ : ∀ a : A, ((a : G), (π a : G)) ∈ T := fun a => (hex a).choose_spec
    refine ⟨π, ?_, ?_⟩
    · constructor
      · intro a a' haa
        have hb : (π a : G) = (π a' : G) := by rw [haa]
        have hpair : ((a : G), (π a : G)) = ((a' : G), (π a' : G)) := h2 (hπ a) (hπ a') hb
        exact Subtype.ext (by simpa using congrArg Prod.fst hpair)
      · intro b
        have hb : (b : G) ∈ T.image Prod.snd := by rw [hsnd]; exact b.2
        obtain ⟨p, hp, hpp⟩ := mem_image.1 hb
        obtain ⟨a', b'⟩ := p
        simp only [Prod.snd] at hpp
        have hbe : (b' : G) = (b : G) := hpp
        have ha : a' ∈ A := by
          have : a' ∈ T.image Prod.fst := mem_image.2 ⟨(a', b'), hp, rfl⟩
          rw [hfst] at this; exact this
        refine ⟨⟨a', ha⟩, ?_⟩
        have hp' : (((⟨a', ha⟩ : A) : G), (π ⟨a', ha⟩ : G)) ∈ T := hπ ⟨a', ha⟩
        have hsame : (((⟨a', ha⟩ : A) : G), (π ⟨a', ha⟩ : G)) = ((a' : G), (b' : G)) := by
          apply h1 hp' hp
          simp [hbe]
        have hpe : (π ⟨a', ha⟩ : G) = (b' : G) := by
          simpa using congrArg Prod.snd hsame
        exact Subtype.ext (by rw [hpe, hbe])
    · intro a a' haa
      exact by simpa using congrArg Prod.fst (h3 (hπ a) (hπ a') haa)
  · rintro ⟨π, hbij, hprod⟩
    classical
    let f : ↥A → G × G := fun a => ((a : G), (π a : G))
    have hinj : Set.InjOn f ↑A.attach := by
      intro a _ a' _ h
      exact Subtype.ext (by simpa [f] using congrArg Prod.fst h)
    have hcard : #(A.attach.image f) = #A := by
      rw [Finset.card_image_of_injOn hinj]
      simp
    have hAB : #A = #B := by
      have e : ↥A ≃ ↥B := Equiv.ofBijective π hbij
      simpa [Finset.card_attach] using Fintype.card_congr e
    have hcardB : #(A.attach.image f) = #B := by rw [hcard, hAB]
    refine ⟨A.attach.image f, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      exact mem_product.2 ⟨a.2, (π a).2⟩
    · exact hcard
    · exact hcardB
    · intro p hp q hq hpq
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      obtain ⟨a', -, rfl⟩ := mem_image.1 hq
      simp only [f, Prod.fst] at hpq
      have haa : a = a' := Subtype.ext hpq
      subst haa
      rfl
    · intro p hp q hq hpq
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      obtain ⟨a', -, rfl⟩ := mem_image.1 hq
      simp only [f, Prod.snd] at hpq
      have : a = a' := hbij.injective (Subtype.ext hpq)
      rw [this]
    · intro p hp q hq hpq
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      obtain ⟨a', -, rfl⟩ := mem_image.1 hq
      have haa : a = a' := hprod (by simpa [f] using hpq)
      subst haa
      rfl

end SnevilySub
