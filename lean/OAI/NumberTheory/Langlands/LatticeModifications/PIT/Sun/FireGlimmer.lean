module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun.Glimmer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.AcBasic

/-! Evaluating glimmer. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun

open scoped Ac

variable {I : Type} {M : Machine I} (c : Sun M)

lemma fire_glimmer (p : Batch M.N) (i j) :
    (c.glimmer p).fire i j =
      (M.bench i).F.map (tScalar (c.act i j) (M.value p i)) := by
  change M.fire i (Mat.glimmer _ _ _ _) = _
  apply M.fire_ext
  intro k l
  rw [← AF.map_seq, tScalar_nat, ← AF.map_seq, ← Mor.seq_assoc]
  by_cases e : k = l
  · subst l
    rw [M.into_off, Mor.aid_seq, Mat.glimmer_same, Ent.eval_glimmer]
  · rw [M.into_off_ne _ _ e, Mor.zero_seq, AF.map_zero, Mat.glimmer_ne _ _ _ _ e,
      Ent.eval_zero]

lemma map_glimmer (v : Viewer M) (p : Batch M.N) (i) :
    v.map (c.glimmer p) i = c.acts v i (M.value p i) := by
  unfold Viewer.map MX.glow
  rw [fire_glimmer]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
