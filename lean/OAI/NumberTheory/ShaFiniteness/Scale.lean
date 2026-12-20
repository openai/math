module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Positive scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

/-- Scale grid. -/
def scale (q : ℚ) : ℝ := Real.exp q

theorem scale_pos (q : ℚ) : 0 < scale q := Real.exp_pos _

theorem scale_add (p q : ℚ) : scale (p + q) = scale p * scale q := by
  rw [scale, Rat.cast_add, Real.exp_add]
  rfl

end OAI.NumberTheory.ShaFiniteness
