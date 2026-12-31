module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fintype.Card

/-!
# Full spark matrices

Vocabulary for the finite projection estimate, P1 calculus:transverse, mixed:polynomial.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Transverse

/-- The rational matrix A is maximally-distance-separating: any subset of columns,
of cardinality at most the number of rows, is independent. Expressed via its rows
spanning on that subset; `κ` is to be finite. -/
def MDS {κ ι : Type*} (A : κ → ι → ℚ) : Prop :=
  ∀ (_ : Fintype κ) (s : Finset ι), s.card ≤ Fintype.card κ → ∀ g : ι → ℚ,
    ∃ f : κ → ℚ, ∀ j ∈ s, ∑ i, f i * A i j = g j

/-- Our standard square full spark matrix (nonzero minors of *all* sizes). -/
def cauchy {n : ℕ} (i j : Fin n) : ℚ :=
  ((i.val + 1 : ℚ) + (j.val + 1 : ℚ))⁻¹

theorem cauchy_comm {n : ℕ} (i j : Fin n) : cauchy i j = cauchy j i := by
  unfold cauchy
  rw [add_comm (_ + _) (_ + _)]

end OAI.NumberTheory.Langlands.Transverse
