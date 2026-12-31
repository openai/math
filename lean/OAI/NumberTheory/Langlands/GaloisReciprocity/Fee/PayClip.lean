module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.MeasureTheory.Langlands.Accrues

/-!
# Tolls and clipping
-/

public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fee

open MeasureTheory.Langlands

variable {S : Static} {X : Screen S} (p : Fee X) {A : Alphabet}
  {a b R T : ℝ}

theorem toll_mono (F : X.Flag A) (h : R ≤ T) : p.toll R F ≤ p.toll T F :=
  add_le_add le_rfl (EReal.coe_le_coe (mul_le_mul_of_nonneg_right h p.total_nonneg))

theorem toll_clip_accrues (F : X.Flag A) (h : -R ≤ b) :
    Accrues (volume.restrict (Set.Ioc (-R) b)) (fun t => p.bill (F.ge t))
      (p.toll R (F.clip (-R) b)) := by
  refine (p.toll_accrues ?_).congr_ae ?_
  · exact Score.inRange_clip _ h
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Score2.toScore_clip, Score.ge_clip, ite_eq_right ht.1.not_ge, ite_eq_left ht.2]

theorem toll_clip_le {F : X.Flag A} (h : F.InRange (-T) a)
    (hr : R ≤ T) (hb : b ≤ a) (hle : -R ≤ b) :
    p.toll R (F.clip (-R) b) ≤ p.toll T F := by
  rw [← (p.toll_clip_accrues F hle).eq]
  exact p.bill_integral_le_toll h measurableSet_Ioc (Set.Ioc_subset_Ioc (neg_le_neg hr) hb)

theorem toll_clip_symm_le {F : X.Flag A} (h : F.InRange (-T) T) (hr : 0 ≤ R) (hle : R ≤ T) :
    p.toll R (F.clip (-R) R) ≤ p.toll T F :=
  p.toll_clip_le h hle hle (neg_le_self hr)

theorem toll_clip_mono (F : X.Flag A) (hr : R ≤ T) (hb : b ≤ a) (hle : -R ≤ b) :
    p.toll R (F.clip (-R) b) ≤ p.toll T (F.clip (-T) a) := by
  have e : (F.clip (-T) a).clip (-R) b = F.clip (-R) b :=
    Score2.toScore_injective (Score.clip_clip _ (neg_le_neg hr) hb)
  rw [← e]
  apply p.toll_clip_le _ hr hb hle
  exact Score.inRange_clip _ ((neg_le_neg hr).trans (hle.trans hb))

theorem toll_scale (F : X.Flag A) (R : ℝ) (ha : 0 ≤ a) :
    p.toll (a * R) (F.scale a) = ↑a * p.toll R F := by
  rw [toll, p.pay_scale F ha, mul_assoc, EReal.coe_mul, toll]
  exact (EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr ha) (EReal.coe_ne_top _) _ _).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fee
