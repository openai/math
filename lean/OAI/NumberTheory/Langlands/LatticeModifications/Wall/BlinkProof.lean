module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Blink
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Awning
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage

/-!
# Arc uniqueness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Ordnance

lemma blinkLaw (R : Roster) [ChartedAPI R.k] : BlinkLaw R where
  arc_unique := by
    intro S O T M hv F t ht x y tx ty b p
    have g : M.map.app x = M.map.app y :=
      hv.layer.hose F.ball_vClosed F.red F.local_red
        (Prod.ext ((R.proj_bij _).1 (tx.trans ty.symm)) b) p
    have u := awning (t := O.t) hv.layer.charted hv.proper hv.iso F.ball_vClosed
      (M.map.app y) (by rw [ty]; change t ≠ 0; rintro rfl; simp at ht)
    exact u.unique g rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
