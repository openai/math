module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Normal density
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Normal

open Real

/-- Standard normal density. -/
def density (x : ℝ) := (√(2 * π))⁻¹ * exp (-x ^ 2 / 2)

/-- Leading term in the upper tail as x → +∞. -/
def leading (x : ℝ) := density x / x

lemma density_pos (x : ℝ) : 0 < density x := by unfold density; positivity

lemma leading_pos {x} (h : 0 < x) : 0 < leading x := div_pos (density_pos x) h

end OAI.NumberTheory.Langlands.Normal
