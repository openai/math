module

public import OAI.Yamabe.LowerBound.CornerCoordinates
public import OAI.Yamabe.MetricCollapse.CometricFamily
public import OAI.Yamabe.LowerBound.AngularSubspace
public import OAI.Yamabe.Surgery.ExceptionalChart

/-!
Collapse in the two angular directions along the exceptional corner.
-/

namespace OAI

namespace Yamabe.LowerBound

open MetricCollapse Surgery Manifolds

/-- Active collapse on the corner core with both angular directions vertical. -/
@[expose] public def CollapsesAtCorner
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [Space X] [Model X E]
    (e : ExceptionalChart X) (s : FamilyField X) : Prop :=
  ∀ x : CornerCoordinates, x.1.1 = 0 → x.2.1 = 0 →
    LocalDecomposition (angularSubspace.prod angularSubspace) (s.pull (e ∘ cornerProjection)) x True

end Yamabe.LowerBound

end OAI
