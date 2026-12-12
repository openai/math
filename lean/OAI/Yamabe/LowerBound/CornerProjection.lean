module

public import OAI.Yamabe.LowerBound.CornerCoordinates
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.TorusCharts
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.AtlasLocalCharts

/-!
The corner projection is surjective and locally a diffeomorphism.
-/

namespace OAI

public section
namespace Yamabe.LowerBound

open Manifolds

theorem cornerProjection_add (x y : CornerCoordinates) : cornerProjection
    (x + y) = cornerProjection x + cornerProjection y := rfl

theorem cornerProjection_surjective : Function.Surjective cornerProjection := by
  rintro ⟨⟨p, a⟩, q, b⟩
  exact ⟨((p, circleLog a), (q, circleLog b)), by simp [cornerProjection]⟩

theorem localDiffeomorphismAt_cornerProjection (x : CornerCoordinates) :
    LocalDiffeomorphismAt ⊤ cornerProjection x :=
  (LocalDiffeomorphismAt.id.prodMap (localDiffeomorphismAt_coe_circle x.1.2)).prodMap (LocalDiffeomorphismAt.id.prodMap (localDiffeomorphismAt_coe_circle x.2.2))

end Yamabe.LowerBound

end

end OAI
