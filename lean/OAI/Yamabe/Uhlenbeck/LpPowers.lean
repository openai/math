module

public import OAI.Yamabe.Uhlenbeck.LpIntegral

namespace OAI

public section

open Filter MeasureTheory
open scoped ENNReal

namespace Yamabe.Uhlenbeck.Estimates.LpBound

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {p q : ℝ≥0∞} {f : X → E} {C : ℝ}

lemma norm_rpow (h : LpBound μ p f C) {r : ℝ} (hr : 0 < r)
    (hq : q * ENNReal.ofReal r = p) :
    LpBound μ q (fun x => ‖f x‖ ^ r) (C ^ r) := by
  obtain ⟨g, mg, hg, hfg⟩ := h.majorant
  have bd : LpBound μ q (fun x => ‖g x‖ ^ r) (C ^ r) := by
    apply of_eLpNorm (mg.norm.pow_const r).aestronglyMeasurable
      (Real.rpow_nonneg h.nonneg _)
    rw [eLpNorm_norm_rpow g mg.aestronglyMeasurable hr, hq, ← ENNReal.ofReal_rpow_of_nonneg h.nonneg hr.le]
    exact ENNReal.rpow_le_rpow (hg.eLpNorm_le mg.aestronglyMeasurable) hr.le
  apply bd.mono_ae'
  filter_upwards [hfg] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (norm_nonneg _) (hx.trans (le_abs_self _)) hr.le

lemma sqrt {f : X → ℝ} (h : LpBound μ p f C) (hq : q = 2 * p := by norm_num) :
    LpBound μ q (fun x => Real.sqrt (f x)) (Real.sqrt C) := by
  rw [Real.sqrt_eq_rpow C]
  apply (h.norm_rpow (by norm_num : (0 : ℝ) < 1 / 2) ?_).mono'
  · intro x
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (le_abs_self _)
  · rw [hq, mul_comm 2 p, mul_assoc, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    rw [ENNReal.ofReal_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]

lemma of_sq (h : LpBound μ p (fun x => ‖f x‖ ^ 2) C)
    (hq : q = 2 * p := by norm_num) :
    LpBound μ q f (Real.sqrt C) :=
  (h.sqrt hq).mono' fun _ => (Real.sqrt_sq (norm_nonneg _)).ge

end Yamabe.Uhlenbeck.Estimates.LpBound

end

end OAI
