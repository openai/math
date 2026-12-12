module

public import OAI.Yamabe.Manifolds.Riemannian.Metric

/-!
The hyperbolic cusp metric in radial and angular coordinates.
-/

namespace OAI

public section
noncomputable section

open Yamabe.Manifolds Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound

open ContinuousLinearMap

/-- Hyperbolic cusp model on the open half-plane `0 < p`
in coordinates `(p,t)`. -/
@[expose] def cuspMetric : Riemannian (ℝ × ℝ) :=
  fun x => (x.1 ^ 2)⁻¹ • (fst ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) +
    x.1 ^ 2 • (snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ)

lemma cuspMetric_apply (x u v : ℝ × ℝ) :
    cuspMetric x u v = u.1 * v.1 / x.1 ^ 2 + x.1 ^ 2 * u.2 * v.2 := by
  change _ * (u.1 * v.1) + _ * (u.2 * v.2) = _
  rw [div_eq_inv_mul, mul_assoc _ u.2]

end Yamabe.LowerBound

end

end

end OAI
