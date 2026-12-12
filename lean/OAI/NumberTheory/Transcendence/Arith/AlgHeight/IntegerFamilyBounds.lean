module

public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.FamilyBounds
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-! # Height bounds for families of integers -/

public section

namespace OAI.NumberTheory.Transcendence.Arith

open Real

/-- A finite list of integers of magnitude at most `exp r` has joint height cost at most `4 + r`. -/
theorem hasBoundedHeightCost_intCast {ι : Type} [Fintype ι] (x : ι → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i, ‖x i‖ ≤ exp r) :
    HasBoundedHeightCost (fun i => (x i : ℂ)) (4 + r) := by
  refine (hasBoundedHeightCost (by rw [jointDegree_intCast]; decide)).mono ?_
  rw [heightCost, jointDegree_intCast, Nat.cast_one]
  linarith only [affineHeight_intCast_le ℂ hr hx]

end OAI.NumberTheory.Transcendence.Arith
