module

public import OAI.NumberTheory.Langlands.BTSmoothing
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating smoothing noise
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open MeasureTheory Set

variable (w : PosReal)

instance widthNoise.probability : IsProbabilityMeasure (widthNoise w) := by
  have hw := w.2
  constructor
  rw [widthNoise, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  field_simp
  ring_nf
  simp


namespace widthNoise

lemma ae_bound : ∀ᵐ x ∂(widthNoise w), |x| ≤ w.val / 2 := by
  have h : ∀ᵐ x ∂volume.restrict (Icc (-(w.val/2)) (w.val/2)), |x| ≤ w.val / 2 :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => abs_le.mpr hx
  rw [ae_iff] at *
  rw [widthNoise, Measure.smul_apply, h, smul_zero]

lemma memLp : MemLp id 2 (widthNoise w) :=
  MemLp.of_bound continuous_id.aestronglyMeasurable (w.val/2)
    ((ae_bound w).mono fun _ hx => by simpa [Real.norm_eq_abs])

lemma variance (x : ℝ) : ∫ y, (x+y)^2 ∂(widthNoise w) = x^2+w.val^2/12 := by
  have hw := w.2
  rw [widthNoise, integral_smul_measure, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left (fun t : ℝ => t^2), integral_pow,
    smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  field_simp
  ring

lemma tail (t : ℝ) :
    w.val * (widthNoise w).real (Ici t) = min (max (w.val/2-t) 0) w.val := by
  have hw := w.2
  rw [measureReal_def, widthNoise, Measure.smul_apply, Measure.restrict_apply measurableSet_Ici,
      show Ici t ∩ Icc _ _ = Icc (max t (-(w.val/2))) (w.val/2) by ext; simp [and_assoc],
      Real.volume_Icc, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_inv_cancel_left₀ hw.ne', ENNReal.toReal_ofReal']
  grind


variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma prod_tail {f : ℝ → ℝ} (hf : Measurable f) :
    w.val * (μ.prod (widthNoise w)).real {p | f p.1 ≤ p.2} =
      ∫ x, min (max (w.val/2 - f x) 0) w.val ∂μ := by
  let E := {p : ℝ × ℝ | f p.1 ≤ p.2}
  have he : MeasurableSet E := measurableSet_le (hf.comp measurable_fst) measurable_snd
  have h := integral_prod (μ := μ) (ν := widthNoise w) (E.indicator (fun _ => w.val))
    ((integrable_const _).indicator he)
  rw [integral_indicator he, setIntegral_const, smul_eq_mul, mul_comm] at h
  refine h.trans (integral_congr_ae (.of_forall fun x => ?_))
  have eq : (fun y => E.indicator (fun _ => w.val) (x,y)) =
      (Ici (f x)).indicator (fun _ => w.val) := by
    ext
    simp [E, indicator]
  dsimp only
  rw [eq, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm, tail]

lemma add_memLp (hμ : MemLp id 2 μ) :
    MemLp id 2 ((μ.prod (widthNoise w)).map (fun p => p.1 + p.2)) := by
  rw [memLp_map_measure_iff continuous_id.aestronglyMeasurable (by fun_prop)]
  exact (hμ.comp_fst _).add ((memLp w).comp_snd _)


lemma add_sq (hμ : MemLp id 2 μ) :
    ∫ t, t^2 ∂((μ.prod (widthNoise w)).map (fun p => p.1 + p.2)) =
      (∫ x, x^2 ∂μ) + w.val^2 * μ.real univ / 12 := by
  rw [integral_map (by fun_prop) (by fun_prop), integral_prod]
  · rw [show (fun x => ∫ y, ((x,y).1 + (x,y).2)^2 ∂(widthNoise w)) =
          (fun x => x^2+w.val^2/12) from funext (variance w),
        integral_add (f := fun x => x^2) hμ.integrable_sq (integrable_const _), integral_const, smul_eq_mul]
    ring
  · exact ((hμ.comp_fst _).add ((memLp w).comp_snd _)).integrable_sq

end widthNoise
end OAI.NumberTheory.Langlands
