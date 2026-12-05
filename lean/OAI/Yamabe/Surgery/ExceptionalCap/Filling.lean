module

public import OAI.Yamabe.Surgery.ArcTorus.Manifold
public import OAI.Yamabe.Surgery.ReferenceCoordinates
public import OAI.Yamabe.Surgery.Drilling.GlueCorner
import OAI.Yamabe.Surgery.TorusSurgery.Operation

namespace OAI

/-!
# The closed manifold X(3,4,0)

The two glued products of pairs of pants form `blockManifold`. Replacing the
tube around the arc torus with slope `μ + λ` gives `arcFilling`. The surgery
below replaces the exceptional corner with a cap of slope `3τ + 4c`.

The manifold is fixed as the scale of the collar around the corner varies.
-/

public section
noncomputable section

open Yamabe.Manifolds

namespace Yamabe.Surgery.ExceptionalCap

/-- Fill the corner by the `p=3` cap instead of the `p=2` cap. -/
@[expose] def surgery : TorusSurgery arcFilling AmbientCapPoint :=
  Drilling.cornerSurgery arcFillingChart.width (Drilling.capped 1 arcFillingChart.raw)

theorem surgery_good : surgery.SurgeryConditions :=
  (arcFillingChart.cornerChart.capped zero_lt_one arcFillingChart.pos (one_mul _).le).cornerSurgery_good

/-- The actual corner surgery. -/
def operation : surgery.Operation (Rn 4) :=
  surgery_good.operate

/-- The closed manifold X(3,4,0). -/
abbrev filledManifold : MeasuredManifold.{0} (Rn 4) :=
  operation.manifold

end Yamabe.Surgery.ExceptionalCap

end

end

end OAI
