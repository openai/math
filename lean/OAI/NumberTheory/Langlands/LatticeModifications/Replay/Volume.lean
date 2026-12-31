module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-! # Rank sums -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

namespace Volume

variable {D : Ac.{0}} [Abel D]
variable (l : Length D ℝ)
variable {X Y : D}

lemma rk_sum {K : Type} (s : Finset K) (f : K → Mor X Y) :
    l.rk (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l.rk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact (l.rk_add_le ..).trans (add_le_add le_rfl ih)

lemma abs_diff (f g : Mor X Y) :
    |l.rk f - l.rk g| ≤ l.rk (f-g) := by
  rw [abs_le]
  have h := l.rk_add_le (f-g) g
  have k := l.rk_sub_le f (f-g)
  rw [sub_add_cancel] at h
  rw [sub_sub_cancel] at k
  constructor <;> linarith

end Volume
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
