module

public import OAI.Yamabe.LowerBound.CuspMetric
public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity

/-!
Local cusp coordinates, total area and cuff parametrizations of the ideal pants metric.
-/

namespace OAI

public section
noncomputable section

open Yamabe.Manifolds Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound

open Yamabe.Surgery Pants

/-- Metric on the interior of the pants core:
locally hyperbolic via cusp charts, with volume at most `2π`.
All sufficiently thin collar parametrizations are cusp charts. -/
structure IdealMetric (m : Riemannian Pants) : Prop where
  chart (x : Pants) (hx : 0 < boundary x) :
    ∃ (f : ℝ × ℝ → Pants) (z : ℝ × ℝ), f z = x ∧ 0 < z.1 ∧
      LocalDiffeomorphismAt ⊤ f z ∧ m.pull f =ᶠ[𝓝 z] cuspMetric
  vol : m.volumeMeasure {x | 0 < boundary x} ≤ ENNReal.ofReal (2 * Real.pi)
  cuff : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (i : Fin 3) (z : ℝ × ℝ),
    0 < z.1 → z.1 < ρ → m.pull (cuffL i) z = cuspMetric z

end Yamabe.LowerBound

end

end

end OAI
