module

public import OAI.Yamabe.Surgery.ArcTorus.Manifold
public import OAI.Yamabe.Surgery.ReferenceCoordinates
public import OAI.Yamabe.Surgery.Drilling.GlueCorner
import OAI.Yamabe.Surgery.TorusSurgery.Operation

/-!
# The closed four-manifolds X(8j+3,11j+4,0)

Two glued products of pairs of pants form `blockManifold`. Replacing a tube
about the arc torus with slope μ + λ gives `arcFilling`. Filling its exceptional
corner with slope (8j+3)τ + (11j+4)c produces `filling j`.

The choice of collar scale in the metric estimates does not change the manifold.
-/

namespace OAI

public section
noncomputable section

open Yamabe.Manifolds

namespace Yamabe.Surgery

namespace ExceptionalCap

/-- Fill the corner by the `p=8j+3` cap instead of the `p=2` cap. -/
@[expose] def surgery (j : ℕ) : TorusSurgery arcFilling AmbientCapPoint :=
  Drilling.cornerSurgery j arcFillingChart.width (Drilling.capped 1 arcFillingChart.raw)

theorem surgery_good (j : ℕ) : (surgery j).SurgeryConditions :=
  (arcFillingChart.cornerChart.capped zero_lt_one arcFillingChart.pos (one_mul _).le).cornerSurgery_good j

/-- The actual corner surgery. -/
def operation (j : ℕ) : (surgery j).Operation (Rn 4) :=
  (surgery_good j).operate

/-- The closed manifold X(8j+3,11j+4,0). -/
abbrev filledManifold (j : ℕ) : MeasuredManifold.{0} (Rn 4) :=
  (operation j).manifold

end ExceptionalCap

/-- Our candidate X(8j+3,11j+4,0) with the specified smooth structure. -/
@[expose] def filling (j : ℕ) : MeasuredManifold.{0} (Rn 4) :=
  ExceptionalCap.filledManifold j

instance (j : ℕ) : Boundaryless (filling j) :=
  inferInstanceAs (Boundaryless (ExceptionalCap.filledManifold j))

end Yamabe.Surgery

end

end

end OAI
