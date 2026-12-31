module

public import OAI.NumberTheory.Langlands.ScoreAlgebra

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Up
public import OAI.NumberTheory.Langlands.SbScoreCoherence
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments

/-!
# Coherence of passive extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open scoped Ac
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D] [TensorMeasured D] [LengthComplete D]

lemma post_pre_pair {X Y : D} (F : Score (Sb X)) (G : Score (Sb Y)) :
    ((post Y X).mapScore F).pair ((pre X Y).mapScore G) = F.mean * G.mean :=
  (Sb.pair X Y).pair_left_right F G

lemma pre_tensor {X : D} (F : Score (Sb X)) (Y : D) :
    (pre Y X).mapScore F = Score.tensor 0 F := by
  rw [Score.tensor_def,Score.cyl,RankHom.mapScore_zero,zero_add]
  rfl

lemma post_tensor {X : D} (F : Score (Sb X)) (Y : D) :
    (post Y X).mapScore F = F.tensor 0 := by
  rw [Score.tensor_def,Score.lcyl,RankHom.mapScore_zero,add_zero]
  rfl

lemma tensor_zero {X Y : D} :
    (Score.tensor (X := X) (Y := Y) 0 0) = 0 := by
  rw [← pre_tensor,RankHom.mapScore_zero]

lemma assoc_post {X : D} (F : Score (Sb X)) (Y Z : D) :
    (tAssoc X Y Z).score ((post Z _).mapScore ((post Y X).mapScore F)) =
      (post (Y ⊗ₒ Z) X).mapScore F := by
  rw [post_tensor,post_tensor,post_tensor,Score.tensor_assoc,tensor_zero]

lemma assoc_mid {Y : D} (F : Score (Sb Y)) (X Z : D) :
    (tAssoc X Y Z).score ((post Z _).mapScore ((pre X Y).mapScore F)) =
      (pre X _).mapScore ((post Z Y).mapScore F) := by
  rw [post_tensor,pre_tensor,pre_tensor,post_tensor,Score.tensor_assoc]
  rfl

lemma assoc_pre {Z : D} (F : Score (Sb Z)) (X Y : D) :
    (tAssoc X Y Z).score ((pre _ Z).mapScore F) =
      (pre X _).mapScore ((pre Y Z).mapScore F) := by
  rw [pre_tensor,pre_tensor,pre_tensor,← Score.tensor_assoc,tensor_zero]

lemma braid_post {X : D} (F : Score (Sb X)) (Y : D) :
    (tBraid X Y).score ((post Y X).mapScore F) = (pre Y X).mapScore F := by
  rw [post_tensor,pre_tensor,Score.tensor_comm]

lemma pre_nat {X X' Y Y' : D} (a : IsoA X X') (b : IsoA Y Y') (F : Score (Sb Y)) :
    (a.tensor b).score ((pre X Y).mapScore F) = (pre X' Y').mapScore (b.score F) := by
  rw [pre_tensor,pre_tensor,Score.tensor_nat,
    show (a.score 0) = 0 from a.rankHom.mapScore_zero]

lemma lunit_pre {X : D} (F : Score (Sb X)) :
    (tLUnit X).score ((pre _ X).mapScore F) = F := by
  rw [pre_tensor,Score.tensor_lunit]

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
