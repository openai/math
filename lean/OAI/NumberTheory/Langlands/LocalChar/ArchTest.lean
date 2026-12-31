module

public import OAI.NumberTheory.Langlands.LocalChar.Gamma
public import OAI.NumberTheory.Langlands.LocalChar.LocalL
public import OAI.NumberTheory.Langlands.MulHaar
import OAI.NumberTheory.Langlands.MulHaarArch
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Archimedean test for local Tate integrals
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Complex _root_.MeasureTheory Set
open scoped ComplexConjugate Real

private lemma gamma_log_integral {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    (∫ u : ℝ, exp (u*a) * exp (-(r*exp u))) = (r : ℂ)^(-a) * Gamma a := by
  rw [cpow_neg, ← inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne),
    ← one_div, ← integral_cpow_mul_exp_neg_mul_Ioi ha hr,
    ← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  congr 1; funext u
  rw [abs_of_pos (Real.exp_pos _), real_smul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos u).ne'), ← ofReal_log (Real.exp_pos u).le,
    Real.log_exp, ofReal_exp]
  simp only [← exp_add]
  ring_nf

private def radialKernel (d : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  2 * (exp (-t*z) * exp (-(d*π * exp (-2*t/d))))

private lemma integral_radialKernel {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : 0 < z.re) :
    (∫ t, radialKernel d z t) = d * ((d*π : ℂ)^(-(d*z/2)) * Gamma (d*z/2)) := by
  let a := (d*z/2 : ℂ)
  let r := d * π
  let g (u : ℝ) := exp (u*a) * exp (-(r*exp u))
  have hd' := ofReal_ne_zero.mpr hd.ne'
  have he (t : ℝ) : radialKernel d z t = 2 * g (-(2/d) * t) := by
    unfold radialKernel g a r
    push_cast
    rw [show -(2/(d:ℂ))*t*(d*z/2) = -t*z by field_simp]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_mul_left g, inv_neg, abs_neg, inv_div,
    abs_of_pos (by positivity), real_smul]
  have ha : 0 < a.re := by dsimp [a]; simp; positivity
  unfold g
  rw [gamma_log_integral ha (show 0 < r from mul_pos hd Real.pi_pos)]
  dsimp [r, a]
  push_cast
  ring

/-- Weight `-m` harmonic on the complex plane. -/
@[expose] def harmonic (m : ℤ) (z : ℂ) : ℂ :=
  if 0 ≤ m then conj z ^ m.natAbs else z ^ m.natAbs

lemma harmonic_neg (m : ℤ) (z : ℂ) : harmonic (-m) z = conj (harmonic m z) := by
  rcases lt_trichotomy m 0 with h|h|h
  · simp [harmonic, h.le, not_le.mpr h]
  · simp [h, harmonic]
  · simp [harmonic, h.le, not_le.mpr h]

lemma harmonic_real (m : ℤ) (x : ℝ) : harmonic m x = (x : ℂ)^m.natAbs := by
  simp [harmonic]

lemma harmonic_mul_phase (m : ℤ) {z : ℂ} (hz : z ≠ 0) :
    harmonic m z * (z / ‖z‖)^m = (‖z‖ : ℂ)^m.natAbs := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by simp [hz]
  unfold harmonic
  split
  · rename_i h
    rw [show (z / ‖z‖)^m = (z / ‖z‖)^m.natAbs by
      rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg h]]
    rw [← mul_pow, ← mul_div_assoc, mul_comm _ z, Complex.mul_conj, normSq_eq_norm_sq,
      ofReal_pow, sq, mul_div_cancel_right₀ _ hn]
  · rename_i h
    rw [show (z / ‖z‖)^m = (z / ‖z‖)⁻¹^m.natAbs by
      rw [← zpow_natCast, Int.natCast_natAbs, abs_of_neg (not_le.mp h), zpow_neg, inv_zpow,
        inv_inv]]
    rw [← mul_pow, inv_div, mul_div_cancel₀ _ hz]

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Archimedean test giving exactly the local L-factor when integrated against
the multiplicative Haar measure normalized to push forward to Lebesgue measure
under minus log modulus. -/
@[expose] def archTest (χ : LocalChar K) (x : K) : ℂ :=
  2 * (harmonic χ.weight (archEmb K x) * exp (-(absDegree K * π * (‖x‖ : ℂ)^2)))

private lemma harmonic_mul_char (χ : LocalChar K) (x : Kˣ) :
    harmonic χ.weight (archEmb K x) * χ x = exp (-(localTime K x).toAdd * χ.shift) := by
  have h := coe_arch χ.weight χ.param x
  rw [χ.arch_weight_param] at h
  have hp := harmonic_mul_phase χ.weight (map_ne_zero (archEmb K) |>.mpr x.ne_zero)
  rw [norm_archEmb] at hp
  rw [h, ← mul_assoc, hp, norm_of_localTime, ofReal_exp, ← exp_nat_mul, ← exp_add, shift,
    localTime_apply]
  push_cast
  ring_nf

private lemma integrand_archTest (χ : LocalChar K) (s : ℂ) (x : Kˣ) :
    χ.integrand χ.archTest s x =
      radialKernel (absDegree K) (s + χ.shift) (localTime K x).toAdd := by
  rw [integrand, archTest, mul_assoc (2:ℂ), mul_right_comm (harmonic ..), harmonic_mul_char]
  rw [norm_of_localTime, ofReal_exp, ← exp_nat_mul, coe_normPow, radialKernel, localTime_apply]
  simp only [mul_assoc, ← exp_add]
  push_cast
  ring_nf

lemma archTest_normPow_zero (s : ℂ) : (normPow K s).archTest 0 = 2 := by
  simp [archTest, harmonic]

lemma zeta_archTest [MeasurableSpace K] [BorelSpace K] (χ : LocalChar K)
    {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    χ.zeta (mulHaar K) χ.archTest s = χ.L s := by
  have hp : MeasurePreserving (fun x ↦ (localTime K x).toAdd) (mulHaar K) volume :=
    localTime_preserving K
  simp_rw [zeta, integrand_archTest]
  have hc : Continuous (radialKernel (absDegree K) (s + χ.shift)) := by
    unfold radialKernel; fun_prop
  have hz : 0 < (s+χ.shift).re := hs.trans_le (add_le_add le_rfl χ.exponent_le_re_shift)
  have hd : (0 : ℝ) < absDegree K := by exact_mod_cast absDegree_pos K
  rw [← integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable, hp.map_eq,
    integral_radialKernel hd hz]
  rcases absDegree_arch K with h | h
  · rw [χ.L_of_real h]; simp [h, Complex.Gammaℝ_def, -mul_eq_mul_right_iff]; ring_nf
  · rw [χ.L_of_complex h]; simp [h, Complex.Gammaℂ_def]; ring_nf

end OAI.NumberTheory.Langlands.LocalChar
