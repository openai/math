module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

namespace OAI

/-! # Pinned exceptional corner profiles
After rescaling the two real momentum axes by L, we use identical
angular length profiles on the axes. The weight may use both momenta.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace Yamabe.Surgery.Drilling

open scoped ContDiff

/-- Angular length and weight profiles in coordinates scaled by `L⁻¹`. -/
structure CornerProfile where
  angularLength : ℝ → ℝ
  weightProfile : ℂ → ℝ
  H0_pos : ∀ x, 0 < angularLength x
  H0_even : ∀ x, angularLength (-x) = angularLength x
  H0_smooth : ContDiff ℝ ∞ angularLength
  H0_core : ∀ x, |x| ≤ 0.4 → angularLength x = 1/40
  H0_tail : ∃ T, ∀ x, T ≤ |x| → angularLength x = |x|
  q0_pos : ∀ z, 0 < weightProfile z
  q0_even : ∀ z, weightProfile (-z) = weightProfile z
  q0_smooth : ContDiff ℝ ∞ weightProfile

namespace CornerProfile

/-- Actual (unrescaled) angular length. -/
def scaledLength (P : CornerProfile) (R x : ℝ) : ℝ :=
    Real.exp (-R) * P.angularLength (x / Real.exp (-R))

/-- Actual weight as a function of momentum. -/
def scaledWeight (P : CornerProfile) (R : ℝ) (z : ℂ) : ℝ := P.weightProfile (z / (Real.exp (-R) : ℂ))

theorem scaledLength_pos (P : CornerProfile) (R x : ℝ) : 0 < P.scaledLength R x :=
  mul_pos (Real.exp_pos _) (P.H0_pos _)

theorem scaledLength_even (P : CornerProfile) (R x : ℝ) : P.scaledLength R
    (-x) = P.scaledLength R x := by
  rw [scaledLength, neg_div, P.H0_even]; rfl

theorem scaledLength_core (P : CornerProfile) (R x : ℝ) (hx : |x| ≤ 0.4 * Real.exp (-R)) :
    P.scaledLength R x = Real.exp (-R) / 40 := by
  rw [scaledLength, P.H0_core, mul_one_div]
  rw [abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
  exact hx

theorem q_pos (P : CornerProfile) (R : ℝ) (z : ℂ) : 0 < P.scaledWeight R z := P.q0_pos _

theorem q_even (P : CornerProfile) (R : ℝ) (z : ℂ) : P.scaledWeight R (-z) = P.scaledWeight R z := by
  rw [scaledWeight, neg_div, P.q0_even]; rfl

end CornerProfile
end Yamabe.Surgery.Drilling

end

end OAI
