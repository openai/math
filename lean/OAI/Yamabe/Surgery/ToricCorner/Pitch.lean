module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

namespace OAI

/-! # Logarithmic speed of a varying pin pitch -/

public noncomputable section
open scoped ContDiff
namespace Yamabe.Surgery.ToricCorner

/-- If `w y` is the width of a pin as a function of transverse cusp momentum `y`, this is
the rate of change of log-width with respect to log-momentum (for `y > 0`). -/
@[expose] def speed (w : ℝ → ℝ) (y : ℝ) : ℝ := y * deriv w y / w y

/-- Local recipe bounds, independent of all scale constants. -/
structure ValidPitch (w : ℝ → ℝ) : Prop where
  pos (y : ℝ) : 0 < w y
  smooth : ContDiff ℝ ∞ w
  speed_nonneg (y : ℝ) : 0 ≤ speed w y
  speed_le (y : ℝ) : speed w y ≤ 6
  acceleration (y : ℝ) : |y * deriv (speed w) y| ≤ 1

end Yamabe.Surgery.ToricCorner

end

end OAI
