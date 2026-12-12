module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Theta

/-! # An example heat time
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open Filter

lemma early_shallow {α : Type} {l : Filter α} {k : α → ℝ} (h : Tendsto k l atTop)
    (hk : ∀ i, 1 < k i) :
    Early l k (fun i => shallow (k i)) where
  pos i := mul_pos (zero_lt_one.trans (hk i)) (Real.rpow_pos_of_pos (Real.log_pos (hk i)) _)
  early := by
    refine Tendsto.congr ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/5)).comp
      (Real.tendsto_log_atTop.comp h))
    intro i
    simp only [Function.comp_apply, shallow]
    rw [mul_div_mul_left _ _ (zero_lt_one.trans (hk i)).ne',
      show -(2/5 : ℝ) = 3 / 5 - 1 by norm_num, Real.rpow_sub_one (Real.log_pos (hk i)).ne']

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
