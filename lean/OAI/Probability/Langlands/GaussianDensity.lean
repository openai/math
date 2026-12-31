module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Standard Gaussian density and products
-/

public section
noncomputable section

namespace OAI.Probability.Langlands

open MeasureTheory ProbabilityTheory
open scoped Real RealInnerProductSpace

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem stdGaussian_prod :
    stdGaussian (WithLp 2 (E × F)) =
      ((stdGaussian E).prod (stdGaussian F)).map (WithLp.toLp 2) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have h : ‖t‖ ^ 2 = ‖t.ofLp.1‖ ^ 2 + ‖t.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
    rfl
  rw [← Complex.ofReal_pow, h]
  push_cast
  ring

theorem stdGaussian_density :
    stdGaussian E = volume.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (- ‖x‖ ^ 2 / 2) / Real.sqrt (2*π) ^ Module.finrank ℝ E)) := by
  let c := Real.sqrt (2*π) ^ Module.finrank ℝ E
  let d := fun x : E => Real.exp (- ‖x‖ ^ 2 / 2) / c
  let ν := volume.withDensity fun x => ENNReal.ofReal (d x)
  have hc : 0 < c := by unfold c; positivity
  have hd (x) : 0 ≤ d x := by unfold d; positivity
  have h (t : E) : charFun ν t = Complex.exp (- ‖t‖ ^ 2 / 2) := by
    rw [charFun_apply]
    unfold ν
    simp only [ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (by unfold d; fun_prop)]
    have hmul (x : E) :
        (d x).toNNReal • Complex.exp (⟪x,t⟫ * Complex.I) =
        Complex.exp (-(1/2) * ‖x‖^2 + Complex.I * ⟪t,x⟫) / c := by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hd x), Complex.real_smul, real_inner_comm]
      unfold d
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [hmul]
    rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num),
      Complex.I_sq, neg_one_mul, show (4 * (1/2) : ℂ) = 2 by norm_num]
    have ce : ((π : ℂ)/(1/2)) ^ (Module.finrank ℝ E / 2 : ℂ) = (c : ℂ) := by
      unfold c
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
        Complex.ofReal_cpow (by positivity)]
      push_cast
      congr 1 <;> ring
    rw [ce, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.ne')]
  have : IsFiniteMeasure ν := by
    constructor
    by_contra! hn
    have hz := h 0
    simp [charFun_apply, Measure.real, top_unique hn] at hz
  change _ = ν
  exact Measure.ext_of_charFun (funext fun t => by rw [h, charFun_stdGaussian])

end OAI.Probability.Langlands
