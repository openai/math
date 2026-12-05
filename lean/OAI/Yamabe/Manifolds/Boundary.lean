module

public import OAI.Yamabe.Manifolds.Model
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism

namespace OAI

/-!
# Manifolds with boundary

`[RegularModel X n] [Unparameterized X] [HasBoundaryCharts X n]` means an ordinary C^n manifold
with (possibly empty) boundary. Compare `[Full X]`.
-/

@[expose] public section

open Set

namespace Yamabe.Manifolds

/-- HasBoundaryCharts-space charts exist, e.g. no codimension-two corners. -/
class HasBoundaryCharts (X : Type*) [outParam (TopologicalSpace X)] [outParam (Space X)]
    {E : outParam (Type*)} [outParam (Model X E)] [outParam (NormedAddCommGroup E)]
    [outParam (NormedSpace ℝ E)] (n : ℕ∞) : Prop where
  chart (x : X) :
    ∃ (f : X → E) (g : E → X) (L : E →L[ℝ] ℝ), LocalInverseWithin n f g univ {z | 0 ≤ L z} x

end Yamabe.Manifolds

end

end OAI
