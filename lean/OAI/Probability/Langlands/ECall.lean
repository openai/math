module

public import OAI.Probability.Langlands.CallSquare
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extended calls and moments

Allow infinite moments of a finite measure; conventions in `Call`.
Useful for proving moment bounds and lower semicontinuity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.Probability.Langlands

/-- Extended call. -/
def eCall (μ : Measure ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (max (x - s) 0) ∂μ

/-- Extended second moment. -/
def eMoment2 (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂μ

variable {μ : Measure ℝ}

theorem antitone_eCall : Antitone (eCall μ) := fun _ _ h =>
  lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (max_le_max (sub_le_sub_left h _) le_rfl)

theorem measurable_eCall : Measurable (eCall μ) := antitone_eCall.measurable

theorem eCall_add_neg_zero (μ : Measure ℝ) :
    eCall μ 0 + eCall (μ.map Neg.neg) 0 = ∫⁻ x, ENNReal.ofReal |x| ∂μ := by
  unfold eCall
  rw [lintegral_map (by fun_prop) measurable_neg, ← lintegral_add_left (by fun_prop)]
  apply lintegral_congr
  intro x
  rw [sub_zero, sub_zero,
    ← ENNReal.ofReal_add (le_max_right ..) (le_max_right ..)]
  congr 1
  exact posPart_add_negPart x

theorem integrable_id_iff_eCall :
    Integrable id μ ↔ eCall μ 0 < ∞ ∧ eCall (μ.map Neg.neg) 0 < ∞ := by
  rw [← ENNReal.add_lt_top, eCall_add_neg_zero]
  simp only [← Real.norm_eq_abs]
  exact ⟨fun h => (hasFiniteIntegral_iff_norm id).mp h.2,
    fun h => ⟨by fun_prop, (hasFiniteIntegral_iff_norm id).mpr h⟩⟩

theorem eMoment2_lt_top :
    eMoment2 μ < ∞ ↔ Integrable (fun x => x ^ 2) μ :=
  (integrable_iff_lintegral_ofReal_lt_top (by fun_prop)
    (.of_forall (fun _ => sq_nonneg _))).symm

theorem eMoment2_eq (h : Integrable (fun x => x ^ 2) μ) :
    eMoment2 μ = ENNReal.ofReal (∫ x, x ^ 2 ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal h (.of_forall (fun _ => sq_nonneg _))).symm

variable [IsFiniteMeasure μ]

theorem eCall_eq (h : Integrable id μ) (s : ℝ) :
    eCall μ s = ENNReal.ofReal (callPayoff μ s) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_hinge h s)
    (.of_forall (fun _ => le_max_right ..))).symm

theorem lintegral_eCall (s : ℝ) :
    2 * (∫⁻ t in Ioi s, eCall μ t) = ∫⁻ x, ENNReal.ofReal (max (x - s) 0 ^ 2) ∂μ := by
  unfold eCall
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop),
    ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_congr fun x => lintegral_Ioi_hinge x s

theorem eMoment2_eq_lintegral_eCall :
    eMoment2 μ = 2 * ∫⁻ t in Ioi 0, eCall μ t + eCall (μ.map Neg.neg) t := by
  rw [lintegral_add_left measurable_eCall, mul_add, lintegral_eCall, lintegral_eCall,
    lintegral_map (by fun_prop) measurable_neg, ← lintegral_add_left (by fun_prop)]
  unfold eMoment2
  apply lintegral_congr
  intro x
  rw [sub_zero, sub_zero, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    simp
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    simp

end OAI.Probability.Langlands
