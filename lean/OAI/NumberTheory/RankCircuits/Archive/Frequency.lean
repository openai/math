/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.Igneous.Giant

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open Igneous NSA Growth ScaleSeq Square


/-- λ of the anchor palette. -/
@[trop_unfold] abbrev wickRatio : ℝˢ := (Q 10000000)⁻¹

def stampBlank (a l t : ℝ) : Stamp :=
  if h : 0 < a ∧ 0 < l ∧ l ≤ 1/2 ∧ 0 < t then
    ⟨⟨a,Real.exp l * a,h.1, by
      simpa using mul_lt_mul_of_pos_right (Real.one_lt_exp_iff.mpr h.2.1) h.1⟩,
      t, h.2.2.2, show Real.exp l * a ≤ _ from by
      refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr h.2.2.1).trans ?_) h.1.le
      rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]⟩
  else default

/-- A slot with parameters (left endpoint, log length, thickness).
Junk outside intended range. -/
@[internal] def stampSlot (a l t : ℝˢ) : Slot := ★(stampBlank a l t)

theorem stampSlot_eq {a l t : ℝˢ} (h : 0 < a ∧ 0 < l ∧ l ≤ 1/2 ∧ 0 < t) :
    (stampSlot a l t).a = a ∧ (stampSlot a l t).ell = l ∧ (stampSlot a l t).t = t := by
  unfold stampSlot
  standardize with h
  push_cast at h
  rw [stampBlank, dite_eq_left h]
  refine ⟨rfl,?_,rfl⟩
  change Real.log (Real.exp l * a / a) = l
  rw [mul_div_cancel_right₀ _ h.1.ne', Real.log_exp]

/-- The VF high slot (main station). -/
def hiSlot := stampSlot anchorFreq (Q 3000000)⁻¹ (hsqrt wickRatio)

theorem hiSlot_eq :
    hiSlot.I.a = anchorFreq ∧ hiSlot.I.ell = (Q 3000000)⁻¹ ∧ hiSlot.t = hsqrt wickRatio :=
  stampSlot_eq (by trop)

attribute [trop_trigger HB.a, trop_trigger HB.ell, trop_trigger Slot.t] hiSlot_eq

theorem good_hi : hiSlot.Good (QS 10000000) := by trop

end OAI.NumberTheory.RankCircuits.Igneous
