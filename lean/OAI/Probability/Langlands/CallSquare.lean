module

public import OAI.Probability.Langlands.Call
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calls and second moments
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OAI.Probability.Langlands

lemma lintegral_Ioi_hinge (x a : ℝ) :
    2 * (∫⁻ t in Ioi a, ENNReal.ofReal (max (x-t) 0)) =
      ENNReal.ofReal (max (x-a) 0 ^ 2) := by
  have e : (∫⁻ t in Ioi a, ENNReal.ofReal (max (x-t) 0)) =
      ∫⁻ t in Ioc a x, ENNReal.ofReal (x-t) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases h : a < t
    · rw [indicator_of_mem (show t ∈ Ioi a from h)]
      rcases le_or_gt t x with ht|ht
      · rw [indicator_of_mem (show t ∈ Ioc a x from ⟨h, ht⟩),
          max_eq_left (sub_nonneg.mpr ht)]
      · rw [indicator_of_notMem (show t ∉ Ioc a x from fun hm ↦ ht.not_ge hm.2),
          max_eq_right (sub_nonpos.mpr ht.le), ENNReal.ofReal_zero]
    · rw [indicator_of_notMem (show t ∉ Ioi a from h),
        indicator_of_notMem (show t ∉ Ioc a x from fun hm ↦ h hm.1)]
  rw [e]
  rcases le_or_gt a x with h|h
  · have c : Continuous fun t : ℝ ↦ x-t := by fun_prop
    have nn : 0 ≤ᵐ[volume.restrict (Ioc a x)] fun t ↦ x-t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using sub_nonneg.mpr ht.2
    have d (t : ℝ) : HasDerivAt (fun y ↦ x*y - y^2/2) (x-t) t := by
      convert! ((hasDerivAt_id' t).const_mul x).sub (((hasDerivAt_id' t).pow 2).div_const 2)
        using 1
      push_cast
      ring
    rw [max_eq_left (sub_nonneg.mpr h),
      ← ofReal_integral_eq_lintegral_ofReal (c.intervalIntegrable a x).1 nn,
      ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ d t)
        (c.intervalIntegrable a x),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [Ioc_eq_empty_of_le h.le, max_eq_right (sub_nonpos.mpr h.le)]
    simp

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma lintegral_callPayoff (h : Integrable id μ) (a : ℝ) :
    2 * (∫⁻ t in Ioi a, ENNReal.ofReal (callPayoff μ t)) =
      ∫⁻ x, ENNReal.ofReal (max (x-a) 0 ^ 2) ∂μ := by
  simp only [callPayoff, ofReal_integral_eq_lintegral_ofReal (integrable_hinge h _)
    (.of_forall fun _ ↦ le_max_right _ _)]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop),
    ← lintegral_const_mul' _ _ (by norm_num)]
  exact lintegral_congr fun x ↦ lintegral_Ioi_hinge x a

lemma integral_callPayoff (h : Integrable id μ) (a : ℝ) :
    2 * (∫ t in Ioi a, callPayoff μ t) = ∫ x, max (x-a) 0 ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (callPayoff_nonneg μ))
      (continuous_callPayoff h).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) (by fun_prop),
    ← lintegral_callPayoff h, ENNReal.toReal_mul]
  norm_num

lemma integrable_iff_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α] {P : Measure α}
    {f : α → ℝ} (hm : AEStronglyMeasurable f P) (hn : 0 ≤ᵐ[P] f) :
    Integrable f P ↔ (∫⁻ x, ENNReal.ofReal (f x) ∂P) < ∞ := by
  rw [← hasFiniteIntegral_iff_ofReal hn]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hm, h⟩⟩

lemma integrableOn_callPayoff_iff (h : Integrable id μ) (a : ℝ) :
    IntegrableOn (callPayoff μ) (Ioi a) ↔ MemLp (fun x ↦ max (x-a) 0) 2 μ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop), IntegrableOn,
    integrable_iff_lintegral_ofReal_lt_top (continuous_callPayoff h).aestronglyMeasurable
      (.of_forall (callPayoff_nonneg μ)),
    integrable_iff_lintegral_ofReal_lt_top (by fun_prop) (.of_forall fun _ ↦ sq_nonneg _),
    ← lintegral_callPayoff h]
  rw [two_mul, ENNReal.add_lt_top, and_self]

lemma memLp_hinge {p : ℝ≥0∞} (h : MemLp id p μ) (a : ℝ) :
    MemLp (fun x ↦ max (x-a) 0) p μ :=
  (h.sub (memLp_const a)).sup (memLp_const 0)

omit [IsFiniteMeasure μ] in
lemma memLp_id_map_neg {p : ℝ≥0∞} (h : MemLp id p μ) :
    MemLp id p (μ.map Neg.neg) :=
  (memLp_map_measure_iff (by fun_prop) measurable_neg.aemeasurable).mpr h.neg

lemma integrableOn_callPayoff (h : MemLp id 2 μ) (a : ℝ) :
    IntegrableOn (callPayoff μ) (Ioi a) :=
  (integrableOn_callPayoff_iff (h.integrable (by norm_num)) a).mpr (memLp_hinge h a)

lemma memLp_two_of_callPayoff (h : Integrable id μ)
    (ht : IntegrableOn (callPayoff μ) (Ioi 0))
    (hb : IntegrableOn (callPayoff (μ.map Neg.neg)) (Ioi 0)) : MemLp id 2 μ := by
  rw [integrableOn_callPayoff_iff h] at ht
  rw [integrableOn_callPayoff_iff (integrable_id_map_neg h),
    memLp_map_measure_iff (by fun_prop) measurable_neg.aemeasurable] at hb
  simp only [sub_zero] at ht hb
  exact (ht.sub hb).ae_eq (.of_forall fun x ↦ posPart_sub_negPart x)

lemma integral_sq_abs_tail (h : MemLp id 2 μ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, max (|x| - a) 0 ^ 2 ∂μ) = 2 * ((∫ t in Ioi a, callPayoff μ t) +
      ∫ t in Ioi a, callPayoff (μ.map Neg.neg) t) := by
  have hi := h.integrable (by norm_num)
  have hn : Integrable (fun x ↦ max (-x-a) 0 ^ 2) μ :=
    ((h.neg.sub (memLp_const a)).sup (memLp_const 0)).integrable_sq
  rw [mul_add, integral_callPayoff hi, integral_callPayoff (integrable_id_map_neg hi),
    integral_map measurable_neg.aemeasurable (by fun_prop),
    ← integral_add (memLp_hinge h a).integrable_sq hn]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, max_eq_right (show -x-a ≤ 0 by linarith)]
    ring
  · rw [abs_of_nonpos hx, max_eq_right (show x-a ≤ 0 by linarith)]
    ring

lemma integral_sq_eq_callPayoff (h : MemLp id 2 μ) :
    (∫ x, x^2 ∂μ) = 2 * ((∫ t in Ioi 0, callPayoff μ t) +
      ∫ t in Ioi 0, callPayoff (μ.map Neg.neg) t) := by
  simpa using integral_sq_abs_tail h (le_refl 0)

end OAI.Probability.Langlands
