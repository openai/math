module

public import OAI.NumberTheory.Langlands.PhysSG.PhysResize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The geometric rate attached to a physical register
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PhysSG

open scoped SG

/-- Syntactic geometric rate (logarithmic size times repetition rate
on a single alphabet, sum on a product). -/
def rate : PhysSG → ℝ
  | Term.unit => 0
  | Term.prod x y => rate x + rate y
  | Term.place w A => w * Real.log (Nat.card A)

@[simp] lemma rate_one : rate PhysSG.one = 0 := rfl

@[simp] lemma rate_prod (x y) : rate (x ⋄₉ y) = rate x + rate y := rfl

@[simp] lemma rate_slot (w) (A : Lab finiteKit) : rate (slot w A) = w * Real.log (Nat.card A) :=
  rfl

lemma rate_nonneg (x) : 0 ≤ rate x := by
  induction x using PhysSG.induction with
  | one => exact le_rfl
  | prod _ _ ih jh => exact add_nonneg ih jh
  | slot w A =>
    rw [rate_slot]
    exact mul_nonneg w.2.le (Real.log_nonneg (by exact_mod_cast Nat.card_pos (α := A)))

lemma rate_resize (c) (x) : rate (resize c x) = rate x / c := by
  induction x using PhysSG.induction with
  | one => rw [rate_one, zero_div]; rfl
  | prod x y ih jh =>
    rw [rate_prod, add_div, ← ih, ← jh]
    rfl
  | slot w A =>
    rw [resize_slot, rate_slot, rate_slot, mul_div_right_comm]
    rfl

end OAI.NumberTheory.Langlands.PhysSG
