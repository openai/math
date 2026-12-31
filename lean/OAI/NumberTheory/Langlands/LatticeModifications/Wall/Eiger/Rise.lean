module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rise.Rise
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.GD.FreshHull
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SlopeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.KiteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowQP
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand

/-! # Closure: rise (height budget)-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger
variable {R : Roster}

open AG
open scoped AG.Concrete
attribute [local instance] chartedAPI landAPI Ground.meadowQPTheorem Shape.kiteAPI_closed

public theorem riseHeightAPI_closed (S : Shape R) : RiseHeightAPI S := by
  apply Rise.riseHeightAPI
  · intro l hl
    have : NeZero l := ⟨hl.ne'⟩
    exact (LandAPI.fresh (S.atlasAct l)).toAiry.tileBase Shape.flightPQP.charted
  · exact cotangentSlopeLaw
  · exact Shape.arborLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eiger
