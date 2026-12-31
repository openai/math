module

public import OAI.NumberTheory.Langlands.Tensor.Format

/-! # Local boxes -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Format

variable {X Y α : Type}

/-- A local box of entries: membership can be tested by a conjunction
of predicates each at a single site. Equivalently, it suffices to test
at each site if the letter there occurs in *some* word of the box.
(When there are no sites only `Set.univ` is a box.) -/
def IsBox (A : Format X α) (P : Set α) : Prop :=
  ∀ i, (∀ x, ∃ j ∈ P, A.eqAt x i j) → i ∈ P

namespace IsBox

theorem univ (A : Format X α) : A.IsBox Set.univ :=
  fun _ _ => Set.mem_univ _

variable {A : Format X α} {P : Set α}

theorem site (x : X) (h : ∀ i j, A.eqAt x i j → j ∈ P → i ∈ P) : A.IsBox P := by
  intro i hi
  obtain ⟨j, hj, e⟩ := hi x
  exact h _ _ e hj

theorem map (h : A.IsBox P) (φ : X → Y) : (A.map φ).IsBox P := by
  intro i hi
  apply h
  intro x
  obtain ⟨j, hj, e⟩ := hi (φ x)
  exact ⟨j, hj, e x rfl⟩

theorem singleton (i : α) : A.IsBox {i} := by
  intro j hj
  apply Set.mem_singleton_iff.mpr
  apply A.sep
  intro x
  obtain ⟨k, hk, e⟩ := hj x
  rwa [Set.mem_singleton_iff.mp hk] at e

end IsBox
end OAI.NumberTheory.Langlands.Tensor.Format
