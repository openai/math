module

public import OAI.Yamabe.Invariant
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.AtlasMathlib
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
import OAI.Yamabe.Conformal.InvariantAgreement
import OAI.Yamabe.Conformal.Supersolutions

/-!
# Yamabe bounds from two curvature estimates

A uniform L² gap for negative scalar curvature gives the upper bound.
A sequence of metrics with sufficiently small total squared scalar
curvature gives the lower bound. Both transfer to the invariant defined
in Mathlib charts.
-/

namespace OAI

namespace Yamabe.Conformal

open Manifolds Yamabe
open scoped Manifold ContDiff

venue X E4
variable [Boundaryless X] [CompactSpace X] [Nonempty X]
  [ChartedSpace Coord4 X] [IsManifold (𝓡 4) ∞ X] [CompatibleCharts (𝓡 4) X]

/-- Use (a) a positive gap for the L² norm of negative part of scalar curvature,
and (b) metrics asymptotically bounding total squared scalar curvature by
128 π². Then we also have the asserted bounds on the Yamabe invariant. -/
public theorem yamabeBounds_of_energy {c : ℝ} (hc : 0 < c)
    (hgap : ∀ g : Riemannian X, g.SmoothMetric ⊤ →
      c ^ 2 ≤ ∫ x, (max (-g.scalar x) 0) ^ 2 ∂g.volumeMeasure)
    (hlower : ∀ ε : ℝ, 0 < ε → ∃ g : Riemannian X, g.SmoothMetric ⊤ ∧
      (∫ x, (g.scalar x) ^ 2 ∂g.volumeMeasure) ≤ 128 * Real.pi ^ 2 + ε) :
    YamabeBounds X c := by
  constructor
  · intro g
    obtain ⟨G, h⟩ := exists_matching_riemannian g
    refine ⟨h.volume_unique, ?_⟩
    rw [h.negNorm, ← Real.sqrt_sq hc.le]
    exact Real.sqrt_le_sqrt (hgap G h.smooth)
  · rw [yamabeInvariant_eq]
    exact ⟨lower_bound_of_scalarEnergy hlower, invariant_le_of_scalarGap hc hgap⟩

end Yamabe.Conformal

end OAI
