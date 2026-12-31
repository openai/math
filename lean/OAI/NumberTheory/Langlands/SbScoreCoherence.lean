module

public import OAI.NumberTheory.Langlands.Score2.SbScore2
public import OAI.NumberTheory.Langlands.Sb.SbPairTensor
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.ScoreProd2
public import OAI.NumberTheory.Langlands.Sb.ShearProd

import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.RankedMoments

/-! Coherence of subobject tensor scores. -/

public section

namespace OAI.NumberTheory.Langlands.Score
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]
variable {X X' Y Y' Z : C}
variable (F : Score (Sb X)) (G : Score (Sb Y)) (H : Score (Sb Z))

theorem gt_tensor (t : ℝ) :
    (F.tensor G).gt t = ⨆ a, ⨆ b, ⨆ (_ : t < a + b), (F.ge a).tensor (G.ge b) := by
  simp only [tensor, IndepPair.gt_tensor, Sb.rect_eq_tensor]

theorem tensor_nat (e : IsoA X X') (d : IsoA Y Y') :
    (e.tensor d).score (F.tensor G) = (e.score F).tensor (d.score G) := by
  unfold tensor IsoA.score
  apply IndepPair.mapScore_tensor
  intro U V
  rw [Sb.rect_eq_tensor, Sb.rect_eq_tensor]
  exact Sb.push_tensor e.hom d.hom U V

theorem tensor_assoc :
    (tAssoc X Y Z).score ((F.tensor G).tensor H) = F.tensor (G.tensor H) := by
  unfold tensor IsoA.score
  apply IndepPair.tensor_assoc
  intro U V W
  simp only [Sb.rect_eq_tensor]
  exact Sb.assoc_push_tensor U V W

theorem tensor_comm :
    (tBraid X Y).score (F.tensor G) = G.tensor F := by
  unfold tensor IsoA.score
  rw [← IndepPair.swap_tensor (P := Sb.pair X Y)]
  refine (IndepPair.mapScore_tensor _ _ _ (Sb.pair Y X) (.id _) (.id _) _ ?_).trans ?_
  · intro V U
    rw [IndepPair.swap_rect, Sb.rect_eq_tensor, Sb.rect_eq_tensor]
    exact Sb.braid_push_tensor U V
  · rw [RankHom.id_mapScore, RankHom.id_mapScore]

theorem prod_tensor :
    (show IsoA (bip X Y ⊗ₒ Z) (bip (X ⊗ₒ Z) (Y ⊗ₒ Z)) from
      (tRight Z).bipIso X Y).score ((F.prod G).tensor H) =
      (F.tensor H).prod (G.tensor H) := by
  apply Score.ext_gt
  intro t
  simp only [IsoA.gt_score, gt_tensor, gt_prod, ge_prod, OrderIso.map_iSup, Sb.prod_iSup]
  exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => Sb.prod_tensor ..

theorem tensor_prod :
    (show IsoA (X ⊗ₒ bip Y Z) (bip (X ⊗ₒ Y) (X ⊗ₒ Z)) from
      (tLeft X).bipIso Y Z).score (F.tensor (G.prod H)) =
      (F.tensor G).prod (F.tensor H) := by
  apply Score.ext_gt
  intro t
  simp only [IsoA.gt_score, gt_tensor, gt_prod, ge_prod, OrderIso.map_iSup, Sb.prod_iSup]
  exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => Sb.tensor_prod ..

theorem tensor_lunit :
    (tLUnit X).score (tensor 0 F) = F := by
  rw [tensor, IndepPair.zero_tensor]
  apply Score.ext
  funext t
  have h := Sb.lunit_push_tensor (F.ge t)
  rw [Sb.top_tensor] at h
  exact h

theorem tensor_runit :
    (tRUnit X).score (F.tensor 0) = F := by
  rw [tensor, IndepPair.tensor_zero]
  apply Score.ext
  funext t
  have h := Sb.runit_push_tensor (F.ge t)
  rw [Sb.tensor_top] at h
  exact h

end OAI.NumberTheory.Langlands.Score

namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}

theorem IsoA.mean_score (e : IsoA X Y) (F : Score (Sb X)) :
    (e.score F).mean = F.mean := by
  rw [score, RankHom.mean_mapScore, scale_rankHom, one_mul]

theorem Score.shear_prod_inf (F G : Score (Sb X)) :
    (bip.shear (aid X)).score (F.prod G) ⊓ (F.prod G) = (F ⊓ G).prod G :=
  Score.ext (funext fun t => Sb.push_shear_aid_prod_inf (F.ge t) (G.ge t))

namespace Score2

variable (F : Score2 (Sb X)) (G : Score2 (Sb Y))

theorem mean_prod : (F.prod G).mean = F.mean + G.mean :=
  Score.mean_prod F.l2.l1 G.l2.l1

variable [Tensor C] [TensorMeasured C]

theorem mean_tensor :
    (F.tensor G).mean = len C Y * F.mean + len C X * G.mean := by
  rw [← Sb.rk_top, ← Sb.rk_top]
  exact (Sb.pair X Y).mean_tensor F.l2.l1 G.l2.l1

theorem norm_tensor_sq :
    dist (F.tensor G) 0 ^ 2 =
      len C Y * dist F 0 ^ 2 + len C X * dist G 0 ^ 2 + 2 * (F.mean * G.mean) := by
  simp only [dist_eq, toScore_zero, Score.d2_zero_sq]
  rw [← Sb.rk_top, ← Sb.rk_top]
  exact (Sb.pair X Y).pair_tensor_self F.l2 G.l2

end Score2
end OAI.NumberTheory.Langlands
