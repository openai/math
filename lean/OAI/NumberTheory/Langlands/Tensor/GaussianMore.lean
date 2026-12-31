module

public import OAI.NumberTheory.Langlands.Tensor.Support
public import OAI.NumberTheory.Langlands.Tensor.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Gaussian integration for mean width -/

public section

open ProbabilityTheory MeasureTheory
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.Langlands.Tensor

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

theorem integrable_suppFun (s : Finset E) : Integrable (suppFun s) (stdGaussian E) := by
  obtain ⟨r,hr⟩ := (s.finite_toSet.image norm).bddAbove
  refine (IsGaussian.integrable_id (μ := stdGaussian E)).norm.mul_const (max r 0)
    |>.mono' (continuous_suppFun s).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact abs_suppFun_le (le_max_right _ _) (fun x hx =>
    le_max_of_le_left (hr (Set.mem_image_of_mem _ hx))) u

theorem stdGaussian_map_adjoint (f : E →ₗᵢ[ℝ] F) :
    (stdGaussian F).map f.toContinuousLinearMap.adjoint = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext u
  have h : charFun (stdGaussian E) u = charFun (stdGaussian F) (f u) := by
    rw [charFun_stdGaussian, charFun_stdGaussian, f.norm_map]
  rw [h, charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
  simp only [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]

theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  simp [Real.norm_eq_abs, ← Complex.ofReal_pow, neg_div]

theorem integral_pos_stdGaussian :
    (∫ x : ℝ, max 0 x ∂(stdGaussian ℝ)) = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [stdGaussian_real, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : (fun x : ℝ => gaussianPDFReal 0 1 x • max 0 x) =
      (Set.Ioi 0).indicator (fun x =>
        (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(1/2) * x^2))) := by
    funext x
    rcases le_or_gt x 0 with hx | hx
    · rw [max_eq_left hx, smul_zero, Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx.not_gt)]
    · rw [max_eq_right hx.le, Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx)]
      rw [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_one,
        show -(x^2)/2 = -(1/2)*x^2 by ring, smul_eq_mul]
      ring
  have h1 : (∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(1/2) * x^2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    push_cast
    rw [integral_mul_cexp_neg_mul_sq (by norm_num)]
    norm_num
  rw [h, integral_indicator measurableSet_Ioi, integral_const_mul, h1, mul_one]

end OAI.NumberTheory.Langlands.Tensor
