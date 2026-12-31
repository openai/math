module

public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Filtration shift of a morphism

Elementary (no measure arguments) version of vanishing of a call.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Mor

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y Z W : C}

def ScoreCost (f : Mor X Y) (F : Score (Sb X)) (G : Score (Sb Y)) (t : ℝ) : Prop :=
  ∀ s, f.push (F.ge s) ≤ G.ge (s - t)

variable {F F' : Score (Sb X)} {G G' : Score (Sb Y)} {H : Score (Sb Z)}
  {f g : Mor X Y} {t u : ℝ}

lemma ScoreCost.mono (hf : f.ScoreCost F G t) (h : t ≤ u) :
    f.ScoreCost F G u :=
  fun s => (hf s).trans (G.ge_antitone (sub_le_sub_left h s))

lemma ScoreCost.seq {g : Mor Y Z} (hf : f.ScoreCost F G t) (hg : g.ScoreCost G H u) :
    (f ≫ₐ g).ScoreCost F H (t+u) := by
  intro s
  rw [seq_push, ← sub_sub]
  exact (g.push_mono (hf s)).trans (hg _)

lemma ScoreCost.add (hf : f.ScoreCost F G t) (hg : g.ScoreCost F G t) :
    (f+g).ScoreCost F G t := by
  intro s
  rw [← sends_iff_push]
  intro x hx
  rw [add_apply]
  exact Sb.add_mem _ (sends_iff_push.mpr (hf s) hx) (sends_iff_push.mpr (hg s) hx)

lemma zero_scoreCost (F : Score (Sb X)) (G : Score (Sb Y)) (t : ℝ) :
    (0 : Mor X Y).ScoreCost F G t := fun _ => by rw [zero_push]; exact bot_le

lemma aid_scoreCost (F : Score (Sb X)) : (aid X).ScoreCost F F 0 :=
  fun s => by rw [aid_push, sub_zero]

lemma scoreCost_zero (f : Mor X Y) : f.ScoreCost 0 0 0 := by
  intro s
  rw [sub_zero]
  simp only [Score.zero_def, Score.ge_constant]
  split
  · exact le_top
  · rw [push_bot]

lemma scoreCost_iff_gt :
    f.ScoreCost F G t ↔ ∀ s, f.push (F.gt s) ≤ G.gt (s - t) := by
  constructor
  · intro h s
    rw [push_le_iff, Score.gt]
    exact iSup₂_le fun u hu => push_le_iff.mp ((h u).trans (G.ge_le_gt (by linarith)))
  · intro h s
    rw [G.ge_eq_iInf_gt]
    refine le_iInf₂ fun u hu => ?_
    refine (f.push_mono (F.ge_le_gt (lt_sub_iff_add_lt.mp hu))).trans ?_
    simpa only [add_sub_cancel_right] using h (u + t)

lemma ScoreCost.add_score (hf : f.ScoreCost F G t) (hg : f.ScoreCost F' G' u) :
    f.ScoreCost (F + F') (G + G') (t+u) := by
  rw [scoreCost_iff_gt]
  intro s
  rw [Score.gt_add, push_le_iff]
  refine iSup₂_le fun ⟨a,b⟩ h => push_le_iff.mp ?_
  rw [Score.gt_add]
  change s < a+b at h
  refine le_iSup₂_of_le (a-t,b-u) (show _ < a-t+(b-u) by linarith) (le_inf ?_ ?_)
  · exact (f.push_mono inf_le_left).trans (hf a)
  · exact (f.push_mono inf_le_right).trans (hg b)

lemma ScoreCost.scale (hf : f.ScoreCost F G t) {x : ℝ} (hx : 0 ≤ x) :
    f.ScoreCost (F.scale x) (G.scale x) (x*t) := by
  rcases hx.eq_or_lt with rfl | h
  · rw [F.scale_neg_or_zero le_rfl, G.scale_neg_or_zero le_rfl, zero_mul]
    exact scoreCost_zero _
  · intro s
    rw [F.ge_scale h, G.ge_scale h, sub_div, mul_div_cancel_left₀ _ h.ne']
    exact hf _

lemma scoreCost_addConst_iff {x y : ℝ} :
    f.ScoreCost (F.addConst x) (G.addConst y) t ↔ f.ScoreCost F G (t + y - x) := by
  constructor
  · intro h s
    specialize h (s+x)
    rwa [Score.ge_addConst, Score.ge_addConst, add_sub_cancel_right,
      show s+x-t-y = s - (t+y-x) by ring] at h
  · intro h s
    rw [Score.ge_addConst, Score.ge_addConst, show s-t-y = s-x - (t+y-x) by ring]
    exact h _

lemma scoreCost_iso {e : IsoA X Y} (h : e.score F = G) :
    e.hom.ScoreCost F G 0 ∧ e.inv.ScoreCost G F 0 := by
  constructor
  · rw [← h]
    intro s
    rw [sub_zero]
    exact le_rfl
  · rw [← show e.symm.score G = F by rw [← h, IsoA.symm_score_score]]
    intro s
    rw [sub_zero]
    exact le_rfl

variable [Tensor C] [TensorMeasured C]

omit [LengthComplete C] in
lemma _root_.OAI.NumberTheory.Langlands.Sb.pair_rect (S : Sb X) (T : Sb Y) :
    (Sb.pair X Y).rect S T = S.tensor T :=
  (S.tensor_eq_inf T).symm

lemma scoreCost_tensor_src_iff {f : Mor (X ⊗ₒ Y) Z} :
    f.ScoreCost (F.tensor G) H t ↔
    ∀ x y : ℝ, f.push ((F.ge x).tensor (G.ge y)) ≤ H.ge (x + y - t) := by
  constructor
  · intro h x y
    rw [← Sb.pair_rect]
    exact (f.push_mono ((Sb.pair X Y).rect_le_ge_tensor F G x y)).trans (h _)
  · intro h
    rw [scoreCost_iff_gt]
    intro s
    rw [Score.tensor, IndepPair.gt_tensor, push_le_iff]
    refine iSup₂_le fun x y => iSup_le fun hs => push_le_iff.mp ?_
    rw [Sb.pair_rect]
    exact (h x y).trans (H.ge_le_gt (by linarith))

lemma ScoreCost.tensor {I : Score (Sb W)} {g : Mor Z W}
    (hf : f.ScoreCost F G t) (hg : g.ScoreCost H I u) :
    (f ⊗ₐ g).ScoreCost (F.tensor H) (G.tensor I) (t+u) := by
  rw [scoreCost_tensor_src_iff]
  intro x y
  rw [Sb.push_tensor, ← Sb.pair_rect]
  rw [show x+y-(t+u) = x-t+(y-u) by ring]
  exact ((Sb.pair Y W).rect_mono (hf x) (hg y)).trans ((Sb.pair Y W).rect_le_ge_tensor ..)

end OAI.NumberTheory.Langlands.Mor

namespace OAI.NumberTheory.Langlands.IsoA

open scoped Ac

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] [Tensor C] [TensorMeasured C]
  {X Y Z W : C} (F : Score (Sb X)) (G : Score (Sb Y)) (H : Score (Sb Z))

lemma tensor_score (e : IsoA X Z) (d : IsoA Y W) :
    (e.tensor d).score (F.tensor G) = (e.score F).tensor (d.score G) :=
  (Sb.pair X Y).mapScore_tensor F G (Sb.pair Z W)
    e.rankHom d.rankHom (e.tensor d).rankHom <| by
      intro S T
      rw [Sb.pair_rect, Sb.pair_rect]
      exact Sb.push_tensor e.hom d.hom S T

lemma score_tAssoc :
    (tAssoc X Y Z).score ((F.tensor G).tensor H) = F.tensor (G.tensor H) :=
  (Sb.pair X Y).tensor_assoc F G H (Sb.pair _ _) (Sb.pair _ _) (Sb.pair _ _)
    (tAssoc X Y Z).rankHom <| by
      intro S T U
      simp only [Sb.pair_rect]
      exact Sb.assoc_push_tensor S T U

lemma score_tBraid :
    (tBraid X Y).score (F.tensor G) = G.tensor F := by
  refine Score.ext_gt fun x => ?_
  rw [gt_score, Score.tensor, Score.tensor, IndepPair.gt_tensor_left, IndepPair.gt_tensor_right,
    map_iSup]
  refine iSup_congr fun y => ?_
  rw [Sb.pair_rect, Sb.pair_rect]
  exact Sb.braid_push_tensor _ _

lemma score_tLUnit :
    (tLUnit X).score (Score.tensor 0 F) = F := by
  refine Score.ext_gt fun x => ?_
  rw [gt_score, Score.tensor, IndepPair.gt_tensor_right, map_iSup]
  apply le_antisymm
  · refine iSup_le fun y => ?_
    rw [Score.zero_def, Score.ge_constant]
    split
    next hy =>
      rw [Sb.pair_rect]
      exact (Sb.lunit_push_tensor _).trans_le (F.gt_antitone (by linarith))
    · rw [IndepPair.bot_rect, map_bot]
      exact bot_le
  · refine le_iSup_of_le 0 ?_
    rw [Score.zero_def, Score.ge_constant, ite_eq_left le_rfl, sub_zero, Sb.pair_rect]
    exact (Sb.lunit_push_tensor _).ge

lemma score_tRUnit :
    (tRUnit X).score (F.tensor 0) = F := by
  refine Score.ext_gt fun x => ?_
  rw [gt_score, Score.tensor, IndepPair.gt_tensor_left, map_iSup]
  apply le_antisymm
  · refine iSup_le fun y => ?_
    rw [Score.zero_def, Score.ge_constant]
    split
    next hy =>
      rw [Sb.pair_rect]
      exact (Sb.runit_push_tensor _).trans_le (F.gt_antitone (by linarith))
    · rw [IndepPair.rect_bot, map_bot]
      exact bot_le
  · refine le_iSup_of_le 0 ?_
    rw [Score.zero_def, Score.ge_constant, ite_eq_left le_rfl, sub_zero, Sb.pair_rect]
    exact (Sb.runit_push_tensor _).ge

end OAI.NumberTheory.Langlands.IsoA
