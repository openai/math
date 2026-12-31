module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Unit-window measure bounds
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set

namespace OAI.NumberTheory.Langlands

/-- Mass bound on closed radius-one intervals. Usually `w` is
`fun t ↦ Real.log (2 + |t|)`, or `fun t ↦ (1 + |t|) ^ k`. -/
def HasUnitBound (μ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t, μ (Icc (t - 1) (t + 1)) ≤ ENNReal.ofReal (C * w t)

end OAI.NumberTheory.Langlands
