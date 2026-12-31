module

public import OAI.NumberTheory.Langlands.WireSys.Flag
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.AcBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.PP.IsoMore

/-! Tensor coherence for wire flags. -/

public section
namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) [S.Complete] {X Y Z X' Y' : C}
variable (x : S.Flag X) (y : S.Flag Y) (z : S.Flag Z)

lemma flag_ext {x x' : S.Flag X} (h : ∀ r, x.ge r = x'.ge r) : x = x' :=
  Score2.ext (funext h)

@[simp] lemma ge_trans (e : IsoA X Y) (r : ℝ) :
    (S.trans e x).ge r = S.map e.hom (x.ge r) := rfl

@[simp] lemma trans_refl : S.trans (IsoA.refl X) x = x := S.flag_ext fun _ => S.map_aid _

lemma trans_trans (e : IsoA X Y) (d : IsoA Y Z) :
    S.trans (e.trans d) x = S.trans d (S.trans e x) := S.flag_ext fun _ => S.map_seq ..

lemma isometry_trans (e : IsoA X Y) : Isometry (S.trans e) :=
  Isometry.of_dist_eq fun a b => by simp [trans, RankHom.dist_mapScore2]

lemma flag_ext' {x x' : S.Flag X} (h : x.toScore = x'.toScore) : x = x' :=
  Score2.ext (congrArg Score.ge h)

variable [S.Independent]

lemma score_tensor :
    (S.tensor x y).toScore = (S.pair _ _).tensor x.toScore y.toScore := rfl

omit [S.Independent] in
lemma score_trans (e : IsoA X Y) :
    (S.trans e x).toScore = (S.rankIso e).mapScore x.toScore := rfl

lemma tensor_nat (e : IsoA X X') (d : IsoA Y Y') :
    S.trans (e.tensor d) (S.tensor x y) = S.tensor (S.trans e x) (S.trans d y) := by
  apply S.flag_ext'
  simp only [score_tensor, score_trans]
  apply IndepPair.mapScore_tensor
  exact S.ten.iso_rect e d

lemma tensor_assoc :
    S.trans (tAssoc X Y Z) (S.tensor (S.tensor x y) z) = S.tensor x (S.tensor y z) := by
  apply S.flag_ext'
  simp only [score_tensor, score_trans]
  apply IndepPair.tensor_assoc
  intro p q r
  simp only [RankPP.rankIso_apply, pair_rect, TensorPP.rect,
    TensorPP.cyl_inf, TensorPP.lcyl_inf]
  rw [S.map_hom_inf, S.map_hom_inf, S.ten.cyl_assoc, S.ten.assoc_lcyl,
    S.ten.lcyl_cyl_eq X Z q, inf_assoc]
  rfl

lemma tensor_braid :
    S.trans (tBraid X Y) (S.tensor x y) = S.tensor y x := by
  apply S.flag_ext'
  simp only [score_tensor, score_trans]
  rw [← (S.pair X Y).swap_tensor]
  refine (IndepPair.mapScore_tensor _ _ _ (S.pair Y X) (.id _) (.id _) _ ?_).trans ?_
  · intro p q
    rw [IndepPair.swap_rect]
    exact S.ten.braid_rect ..
  · rw [RankHom.id_mapScore, RankHom.id_mapScore]

lemma tensor_runit :
    S.trans (tRUnit X) (S.tensor x 0) = x := by
  unfold tensor
  rw [IndepPair.tensor2_zero]
  exact S.flag_ext fun r => S.ten.cyl_unit _

lemma tensor_lunit :
    S.trans (tLUnit X) (S.tensor 0 x) = x := by
  have : (tBraid (tUnit C) X).trans (tRUnit X) = tLUnit X :=
    IsoA.ext (tBraid_tRUnit X)
  rw [← this, trans_trans, tensor_braid, tensor_runit]

end OAI.NumberTheory.Langlands.WireSys
