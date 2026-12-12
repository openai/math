module

public import OAI.Yamabe.Surgery.ExceptionalCap.Filling
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
import OAI.Yamabe.LowerBound.HyperbolicPants
import OAI.Yamabe.LowerBound.StretchingCusps
import OAI.Yamabe.LowerBound.Block.CollapsingMetrics
import OAI.Yamabe.LowerBound.Block.ScalarCost
import OAI.Yamabe.LowerBound.ArcTwist
import OAI.Yamabe.LowerBound.CornerFilling
import OAI.Yamabe.MetricCollapse.SmoothMetrics

/-!
For each filling, smooth metrics have integrated squared scalar curvature at most 128π² plus
any prescribed positive error. Start with the two products of hyperbolic pants and pass a
collapsing metric family through the arc twist and the exceptional corner surgery.
-/

namespace OAI

open Filter MeasureTheory

namespace Yamabe.LowerBound

open Surgery Manifolds

/-- On each filling the integrated squared scalar curvature of smooth metrics can be made
at most 128π² plus any prescribed positive error. -/
public theorem exists_metric_scalar_cost_le (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : Riemannian (filling j), g.SmoothMetric ⊤ ∧
      (∫ x, g.scalar x ^ 2 ∂g.volumeMeasure) ≤ 128 * Real.pi ^ 2 + ε := by
  -- Exact hyperbolic cusps to stretch from.
  obtain ⟨_, pants⟩ := exists_idealMetric
  -- Collapse the block manifold
  -- near both surgery regions.
  obtain ⟨_, _, _, model, corner, arc⟩ :=
    Block.exists_model pants.admitsStretch
  -- Cost estimate from the two blocks.
  have initial := model.hasCostBound
  -- Continue through arc surgery.
  obtain ⟨_, middle, corner'⟩ := arc.twist initial corner
  -- And through the final surgery.
  obtain ⟨s, hs⟩ := corner'.fill middle (ExceptionalCap.operation j).isMarking
  -- Read off a sufficiently late metric.
  obtain ⟨n, hn⟩ := (hs.bound ε hε).exists
  rw [scalarCost, Measure.restrict_univ] at hn
  exact ⟨s.metric n, hs.regular.regular_metric n, hn⟩

end Yamabe.LowerBound

end OAI
