module

public import OAI.NumberTheory.Langlands.Degree.HNMean
public import OAI.NumberTheory.Langlands.Degree.HNSlice
import OAI.NumberTheory.Langlands.PairInd
import OAI.Probability.Langlands.Call

/-!
# HN majorant

P5 projection: the slope flag majorizes the degree. Instead of finite meshes,
use one subdivision and the fact that HN in the lower slice is dominated by
the restriction of HN. Compare means to conclude.
-/

public section

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

open _root_.MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]


theorem Score.mean_inf_eq {F : Score L} (hf : F.L1) (t : ℝ) :
    (F ⊓ .constant t).mean = F.mean - callPayoff F.law t := by
  rw [(F.realizes.inf (F.grid.realizes_constant t)).mean, law_grid,
    mean, callPayoff, ← integral_sub hf (integrable_hinge hf t)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp
  rcases le_total x t with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]

namespace Degree

variable (D : Degree L)

omit [CutOK L] in
theorem total_low {a : L} (ha : D a ≠ ⊥) :
    (D.low ha).total = (D a).toReal := by simp [total_slice]

omit [CutOK L] in
theorem coe_total_low {a : L} (ha : D a ≠ ⊥) :
    ((D.low ha).total : EReal) = D a := by simp

theorem le_pair_hn (a : L) :
    D a ≤ (D.hn.pair (.ind a) : EReal) := by
  by_cases ha : D a = ⊥
  · simp [ha]
  rw [Score.pair_ind_eq_mean, ← D.coe_total_low ha,
    ← mean_hn, EReal.coe_le_coe_iff]
  exact Score.mean_monotone (D.low ha).hn_l1 (D.hn_l1.slice _) (hn_low_le ha)

theorem Tight.eq_pair_hn {D : Degree L} {a} (h : D.Tight a) :
    D a = (D.hn.pair (.ind a) : EReal) := by
  rw [Score.pair_ind_eq_mean, ← hn_low h, mean_hn, coe_total_low]

theorem tight_iff_eq_pair_hn (a : L) :
    D.Tight a ↔ D a = (D.hn.pair (.ind a) : EReal) := by
  refine ⟨Tight.eq_pair_hn, fun h => ?_⟩
  have ha : D a ≠ ⊥ := h ▸ EReal.coe_ne_bot _
  have hlo : (D.low ha).hn = D.hn.slice bot_le := by
    refine Score.eq_of_le_of_mean_ge (D.low ha).hn_l1
      (D.hn_l1.slice _) (hn_low_le ha) ?_
    rw [mean_hn, total_low, h, EReal.toReal_coe, Score.pair_ind_eq_mean]
  have hhi : D.hn.slice le_top = (D.high ha).hn := by
    refine Score.eq_of_le_of_mean_ge (D.hn_l1.slice _) (D.high ha).hn_l1
      (le_hn_high ha) ?_
    rw [mean_hn, total_slice, h, EReal.toReal_coe,
      Score.mean_slice D.hn_l1, Score.pair_ind_top, mean_hn]
    exact le_refl _
  have hsum : D.hn.law = (D.low ha).hn.law + (D.high ha).hn.law := by
    rw [hlo, ← hhi]
    exact D.hn.cutLaw_top.symm.trans (D.hn.cutLaw_slice _)
  refine ⟨ha, fun t => ?_⟩
  rw [profit_eq_callPayoff, profit_eq_callPayoff, profit_eq_callPayoff, hsum]
  exact integral_add_measure
    (integrable_hinge (D.low ha).hn_l1 _) (integrable_hinge (D.high ha).hn_l1 _)

theorem sub_profit_low_le_pair {a : L} (ha : D a ≠ ⊥) (t : ℝ) :
    D a - ↑((D.low ha).profit t) ≤ ((D.hn ⊓ .constant t).pair (.ind a) : EReal) := by
  rw [profit_eq_callPayoff, Score.pair_ind_eq_mean]
  conv_lhs =>
    arg 1
    rw [← D.coe_total_low ha, ← mean_hn]
  rw [← EReal.coe_sub, ← Score.mean_inf_eq (D.low ha).hn_l1, EReal.coe_le_coe_iff]
  have h1 : (Score.constant (L := L) t).L1 := (Score.bounded_constant _).l2.l1
  refine Score.mean_monotone
    ((D.low ha).hn_l1.inf (Score.bounded_constant _).l2.l1)
    ((D.hn_l1.inf h1).slice _) (fun u => ?_)
  have hh := hn_low_le ha u
  simp only [Score.ge_slice] at hh
  simp only [Score.ge_slice, Score.ge_inf, Score.ge_constant]
  split
  · simpa using hh
  · rw [inf_bot_eq]; exact bot_le

end Degree
end OAI.NumberTheory.Langlands
