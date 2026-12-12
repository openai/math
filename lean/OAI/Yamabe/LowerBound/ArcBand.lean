module

public import OAI.Yamabe.Surgery.ArcTorus.Tube
public import OAI.Yamabe.MetricCollapse.CometricFamily
public import OAI.Yamabe.LowerBound.AngularSubspace
public import OAI.Yamabe.LowerBound.CornerCoordinates

/-!
A cometric collapses along the angular direction on a band around the arc torus.
-/

namespace OAI

namespace Yamabe.LowerBound

open MetricCollapse Surgery

/-- Active angular collapse on a band in the lifted arc coordinates. -/
@[expose] public def CollapsesOnArc (s : FamilyField blockManifold) : Prop :=
  ∃ u : ℝ, 0 < u ∧ 2 * u < ArcTorus.radius / 4 ∧
    ∀ x : CornerCoordinates, |x.1.1| < ArcTorus.radius / 2 → u < x.2.1 → x.2.1 < 2 * u →
      LocalDecomposition (Submodule.prod ⊥ angularSubspace) (s.pull (ArcTorus.tube ∘ cornerProjection)) x True

end Yamabe.LowerBound

end OAI
