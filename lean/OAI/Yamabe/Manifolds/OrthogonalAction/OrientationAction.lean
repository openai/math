module

public import OAI.Yamabe.Manifolds.Bundle.OrthogonalAction
public import Mathlib.Topology.Algebra.Module.Determinant

namespace OAI

public section

namespace Yamabe.Manifolds

/-- The rotations acting on solder components preserve orientation. -/
class OrthogonalAction.Oriented (G : Type*) [Group G] [TopologicalSpace G] [Space G]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [OrthogonalAction G V] : Prop where
  det : ∀ g, (OrthogonalAction.rot G V g).toContinuousLinearMap.det = 1

end Yamabe.Manifolds

end

end OAI
