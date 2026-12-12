module

public import OAI.Yamabe.MetricCollapse.CometricFamily
public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.Manifolds.MeasuredManifold

/-!
The cost of a Riemannian metric on a set is the integral of squared scalar curvature over
that set. The family bound allows an arbitrarily small error above 128π².
-/

namespace OAI

@[expose] public noncomputable section

open Filter MeasureTheory

namespace Yamabe.LowerBound

open MetricCollapse Manifolds
open scoped Yamabe.NormedInstances

venues X E

/-- Cost = integral of scalar curvature squared. Used with smooth metrics on compact
manifolds, and to integrate over geometric blocks whose scalar curvature is constant. -/
def scalarCost (g : Riemannian X) (u : Set X) : ℝ :=
  ∫ x in u, g.scalar x ^ 2 ∂g.volumeMeasure

/-- A recipe for metrics with scalar-curvature energy asymptotically at most
`128 π²`, the benchmark cost from two hyperbolic pants-products. -/
structure HasCostBound (s : FamilyField X) : Prop where
  regular : RegularFamily s
  bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, scalarCost (s.metric n) Set.univ ≤ 128 * Real.pi ^ 2 + ε

end Yamabe.LowerBound

end

end OAI
