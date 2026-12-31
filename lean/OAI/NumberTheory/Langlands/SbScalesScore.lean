module

public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.ScoreProd
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
import OAI.NumberTheory.Langlands.AFProd

/-!
# Transporting direct sums and tensor products of flags
-/

public section
namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] [Measured C] [Measured D]
variable [LengthComplete C] [LengthComplete D] {X Y : C} {r : ℝ}
variable (F : Score (Sb X)) (G : Score (Sb Y))

theorem AF.Scales.score_prod {L : AF C D} (s : L.Scales r) :
    (L.bipIso X Y).score (s.score (F.prod G)) = (s.score F).prod (s.score G) := by
  apply Score.ext; funext t
  rw [IsoA.ge_score, ge_score, Score.ge_prod, Score.ge_prod, ge_score, ge_score]
  refine L.push_bipIso_of_functorial (fun _ => L.sub) ?_ _ _
  intro X Y f S T h
  rw [← s.exact.sub_push]
  exact (s.rankHom _).monotone h

variable [Tensor C] [Tensor D] [TensorMeasured C] [TensorMeasured D]

theorem TFun.score_tensor (L : TFun C D) (s : L.toAF.Scales r) :
    s.score (F.tensor G) = (L.mul X Y).score ((s.score F).tensor (s.score G)) := by
  rw [← (L.mul X Y).score_symm_score (s.score _)]
  apply congrArg
  unfold Score.tensor AF.Scales.score IsoA.score
  rw [← RankHom.comp_mapScore]
  apply IndepPair.mapScore_tensor
  intro U V
  rw [Sb.rect_eq_tensor, Sb.rect_eq_tensor]
  change (L.mul X Y).inv.push (L.sub (U.tensor V)) =
    (L.sub U).tensor (L.sub V)
  rw [L.sub_tensor s.exact.rightExact, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

end OAI.NumberTheory.Langlands
