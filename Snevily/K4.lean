import Snevily.SnevilySubsquare

/-!
# Proposition 1.4 for `k = 4`: the reduction to one finite statement

The paper settles `k = 4` by enumerating `4 × 4` arrays that satisfy the quadrangle criterion of
Lemma 2.3. This file does the part of that argument that is pure bookkeeping, inside the kernel: it
proves that the enumerable statement `Residue` below implies the `k = 4` case of Proposition 1.4
for a subsquare of the table of an arbitrary group.

`Residue` is a proposition about arrays `Fin 4 → Fin 4 → Fin n` with `n ≤ 16`: every such array

* with distinct rows and distinct columns,
* satisfying the quadrangle criterion, and
* with no intercalate

has a transversal. A `4 × 4` array has sixteen entries, so the entries of any array over an
arbitrary type form a finset of at most sixteen elements, and the array can be relabelled by that
finset's indexing (`k4_of_residue`); `hasTransversal_card_four_of_residue` then reads the result
for finsets in a group.

What is *not* done here is the finite check of `Residue` itself, and the kernel cannot do it alone:
under the canonical labelling of the paper the arrays with distinct rows and columns number
17 427 192, of which 1 759 476 satisfy the criterion and 18 have no transversal, and a kernel loop
of that length does not run (measured on Lean 4.25.0: `decide` fails at `List.range 200000` on the
recursion depth limit, and overflows the stack with the limit raised). So `Residue` is left as a
hypothesis, and this file isolates it: every other step of the paper's `k = 4` argument is here.
-/

open Finset Function

namespace SnevilySub

variable {α : Type*}

/-- `L` has a transversal: some permutation of the columns makes the four entries `L i (σ i)`
pairwise distinct. -/
def HasTrav (L : Fin 4 → Fin 4 → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), Injective (fun i => L i (σ i))

/-- The quadrangle criterion, Lemma 2.3, in the equality form of the paper. -/
def Quadrat (L : Fin 4 → Fin 4 → α) : Prop :=
  ∀ (i₁ i₂ m₁ m₂ j₁ l₁ j₂ l₂ : Fin 4), L i₁ j₁ = L i₂ j₂ → L i₁ l₁ = L i₂ l₂ →
    L m₁ j₁ = L m₂ j₂ → L m₁ l₁ = L m₂ l₂

/-- An intercalate: a `2 × 2` subarray `x y / y x` with `x ≠ y`. -/
def HasIntercalate (L : Fin 4 → Fin 4 → α) : Prop :=
  ∃ i₁ i₂ j₁ j₂ : Fin 4, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ L i₁ j₁ = L i₂ j₂ ∧ L i₁ j₂ = L i₂ j₁

/-- Every row of `L` is injective. -/
def RowsInj (L : Fin 4 → Fin 4 → α) : Prop := ∀ i, Injective (L i)

/-- Every column of `L` is injective. -/
def ColsInj (L : Fin 4 → Fin 4 → α) : Prop := ∀ j, Injective (fun i => L i j)

/-! ## Relabelling the entries -/

/-- If two arrays have the same equality pattern, they have the same transversals. -/
theorem hasTrav_congr {β : Type*} (L : Fin 4 → Fin 4 → α) (M : Fin 4 → Fin 4 → β)
    (hML : ∀ i j i' j', M i j = M i' j' → L i j = L i' j')
    (hLM : ∀ i j i' j', L i j = L i' j' → M i j = M i' j') : HasTrav M ↔ HasTrav L :=
  ⟨fun ⟨σ, hσ⟩ => ⟨σ, fun i j hij => hσ (hLM i (σ i) j (σ j) hij)⟩,
   fun ⟨σ, hσ⟩ => ⟨σ, fun i j hij => hσ (hML i (σ i) j (σ j) hij)⟩⟩

/-- Relabelling the entries preserves the quadrangle criterion. -/
theorem quadrat_congr {β : Type*} (L : Fin 4 → Fin 4 → α) (M : Fin 4 → Fin 4 → β)
    (hML : ∀ i j i' j', M i j = M i' j' → L i j = L i' j')
    (hLM : ∀ i j i' j', L i j = L i' j' → M i j = M i' j') : Quadrat M ↔ Quadrat L := by
  refine ⟨fun hM i₁ i₂ m₁ m₂ j₁ l₁ j₂ l₂ h1 h2 h3 => hML m₁ l₁ m₂ l₂ ?_,
    fun hL i₁ i₂ m₁ m₂ j₁ l₁ j₂ l₂ h1 h2 h3 => hLM m₁ l₁ m₂ l₂ ?_⟩
  · exact hM i₁ i₂ m₁ m₂ j₁ l₁ j₂ l₂ (hLM i₁ j₁ i₂ j₂ h1) (hLM i₁ l₁ i₂ l₂ h2)
      (hLM m₁ j₁ m₂ j₂ h3)
  · exact hL i₁ i₂ m₁ m₂ j₁ l₁ j₂ l₂ (hML i₁ j₁ i₂ j₂ h1) (hML i₁ l₁ i₂ l₂ h2)
      (hML m₁ j₁ m₂ j₂ h3)

/-- Relabelling the entries preserves the absence of intercalates. -/
theorem intercalate_congr {β : Type*} (L : Fin 4 → Fin 4 → α) (M : Fin 4 → Fin 4 → β)
    (hML : ∀ i j i' j', M i j = M i' j' → L i j = L i' j')
    (hLM : ∀ i j i' j', L i j = L i' j' → M i j = M i' j') :
    HasIntercalate M ↔ HasIntercalate L := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, e1, e2⟩
    exact ⟨i₁, i₂, j₁, j₂, h1, h2, hML i₁ j₁ i₂ j₂ e1, hML i₁ j₂ i₂ j₁ e2⟩
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, e1, e2⟩
    exact ⟨i₁, i₂, j₁, j₂, h1, h2, hLM i₁ j₁ i₂ j₂ e1, hLM i₁ j₂ i₂ j₁ e2⟩

/-! ## The entries of an array as a finset -/

/-- The entries of `L`, as a finset. -/
def used [DecidableEq α] (L : Fin 4 → Fin 4 → α) : Finset α :=
  Finset.univ.image (fun p : Fin 4 × Fin 4 => L p.1 p.2)

theorem card_used_le [DecidableEq α] (L : Fin 4 → Fin 4 → α) : (used L).card ≤ 16 :=
  calc (used L).card ≤ (Finset.univ : Finset (Fin 4 × Fin 4)).card := Finset.card_image_le
    _ = 16 := by simp

theorem mem_used [DecidableEq α] (L : Fin 4 → Fin 4 → α) (i j : Fin 4) : L i j ∈ used L :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-! ## The finite statement, and the reduction to it -/

/-- The one finite statement the enumeration of the paper has to establish: a `4 × 4` array over
`Fin n` (`n ≤ 16`) with distinct rows and columns, satisfying the quadrangle criterion and with no
intercalate, has a transversal. -/
def Residue : Prop :=
  ∀ (n : ℕ) (_ : n ≤ 16) (L : Fin 4 → Fin 4 → Fin n),
    RowsInj L → ColsInj L → Quadrat L → ¬ HasIntercalate L → HasTrav L

/-- `Residue` gives the `k = 4` case for arrays over an arbitrary type: relabel the entries by the
indexing of the finset of entries, apply the finite statement, relabel back. -/
theorem k4_of_residue (h : Residue) [DecidableEq α] (L : Fin 4 → Fin 4 → α) (hr : RowsInj L)
    (hc : ColsInj L) (hq : Quadrat L) (hi : ¬ HasIntercalate L) : HasTrav L := by
  classical
  let e := (used L).equivFin
  let L' : Fin 4 → Fin 4 → Fin (used L).card := fun i j => e ⟨L i j, mem_used L i j⟩
  have hML : ∀ i j i' j', L' i j = L' i' j' → L i j = L i' j' := by
    intro i j i' j' hij
    exact congrArg Subtype.val (e.injective hij)
  have hLM : ∀ i j i' j', L i j = L i' j' → L' i j = L' i' j' := by
    intro i j i' j' hij
    exact congrArg e (Subtype.ext hij)
  have hr' : RowsInj L' := fun i x y hxy => hr i (hML i x i y hxy)
  have hc' : ColsInj L' := fun j x y hxy => hc j (hML x j y j hxy)
  have hq' : Quadrat L' := (quadrat_congr L L' hML hLM).mpr hq
  have hi' : ¬ HasIntercalate L' := fun hcon => hi ((intercalate_congr L L' hML hLM).mp hcon)
  exact (hasTrav_congr L L' hML hLM).mp
    (h (used L).card (card_used_le L) L' hr' hc' hq' hi')

/-! ## Proposition 1.4, `k = 4`, for a subsquare of a group table -/

section group

variable {G : Type*} [Group G] [DecidableEq G]

/-- The subsquare `A × B` has no intercalate. -/
def NoIntercalateSub (A B : Finset G) : Prop :=
  ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
    ¬ (a₁ * b₁ = a₂ * b₂ ∧ a₁ * b₂ = a₂ * b₁)

omit [DecidableEq G] in
/-- A subsquare of the table of a group satisfies the quadrangle criterion. -/
theorem quadrat_mul (a b : Fin 4 → G) : Quadrat (fun i j => a i * b j) := by
  have key : ∀ (p q u v : G), p * u = q * v → q⁻¹ * p = v * u⁻¹ := by
    intro p q u v huv
    calc q⁻¹ * p = q⁻¹ * (p * u) * u⁻¹ := by group
      _ = q⁻¹ * (q * v) * u⁻¹ := by rw [huv]
      _ = v * u⁻¹ := by group
  intro i₁ i₂ m₁ m₂ j₁ l₁ j₂ l₂ h1 h2 h3
  have e1 : (a i₂)⁻¹ * a i₁ = b j₂ * (b j₁)⁻¹ := key _ _ _ _ h1
  have e2 : (a m₂)⁻¹ * a m₁ = b j₂ * (b j₁)⁻¹ := key _ _ _ _ h3
  have e3 : (a i₂)⁻¹ * a i₁ = b l₂ * (b l₁)⁻¹ := key _ _ _ _ h2
  have h4 : (a m₂)⁻¹ * a m₁ = b l₂ * (b l₁)⁻¹ := by rw [e2, ← e1, e3]
  have := congrArg (fun x => a m₂ * x * b l₁) h4
  simpa [mul_assoc] using this

/-- Proposition 1.4, `k = 4`, for a group: given `Residue`, a `4 × 4` subsquare of the table of a
group without an intercalate has a transversal. -/
theorem hasTransversal_card_four_of_residue (h : Residue) {A B : Finset G} (hA : #A = 4)
    (hB : #B = 4) (hi : NoIntercalateSub A B) : HasTransversal A B := by
  obtain ⟨a, rfl⟩ := exists_fin_embedding A hA
  obtain ⟨b, rfl⟩ := exists_fin_embedding B hB
  have hr : RowsInj (fun i j => a i * b j) := fun i x y hxy => b.injective (mul_left_cancel hxy)
  have hc : ColsInj (fun i j => a i * b j) := fun j x y hxy => a.injective (mul_right_cancel hxy)
  have hq : Quadrat (fun i j => a i * b j) := quadrat_mul a b
  have hi' : ¬ HasIntercalate (fun i j => a i * b j) := by
    rintro ⟨i₁, i₂, j₁, j₂, h1, h2, e1, e2⟩
    exact hi (a i₁) (by simp) (a i₂) (by simp) (a.injective.ne h1) (b j₁) (by simp)
      (b j₂) (by simp) (b.injective.ne h2) ⟨e1, e2⟩
  obtain ⟨σ, hσ⟩ := k4_of_residue h _ hr hc hq hi'
  exact hasTransversal_of_fin a b σ hσ

end group

end SnevilySub
