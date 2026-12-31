module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tiler
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.TilerProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.GD.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Bed

/-! # Accessible cuts from tiles -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Wall

attribute [local instance]
  chartDim ampleAPI GD.tileAPI landAPI Shape.bedAPI_closed

theorem tilerTheorem (R : Wall.Roster) : Tiler R := by
  apply Hasse.tiler
  · intro S O Y _
    exact (LandAPI.fresh Y.act).toAiry
  · intro S O Y hy alt t hd
    have : NeZero O.level := ⟨alt.pos.ne'⟩
    refine le_bot_iff.mp fun x hx =>
      False.elim ((Y.bed hy).floor t.closed t.stable ⟨x,hx⟩ ?_)
    rw [← t.range]
    exact Cup.Slim.range (hy.red t.closed.isLocallyClosed) hy hd _

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
