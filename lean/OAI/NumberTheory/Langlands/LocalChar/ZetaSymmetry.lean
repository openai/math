module

public import OAI.NumberTheory.Langlands.LocalChar.ZetaTest
import OAI.NumberTheory.Langlands.LocalChar.LocalLBasic
import OAI.NumberTheory.Langlands.HeckeUnitary

/-!
# Twist, duality and unitarity of local Tate factors
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

open _root_.MeasureTheory Langlands.MerUnits
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

variable {ψ : AddCharacter K}

lemma dual_strip {χ : LocalChar K} {s : ℂ} (hs : s.re + χ.exponent ∈ Set.Ioo 0 1) :
    (1-s).re + χ⁻¹.exponent ∈ Set.Ioo 0 1 := by
  simp only [Complex.sub_re, Complex.one_re, exponent_inv]
  constructor <;> linarith [hs.1, hs.2]

private lemma inv_mul_normPow (χ : LocalChar K) (z : ℂ) :
    (χ * normPow K z)⁻¹ = χ⁻¹ * normPow K (-z) := by rw [normPow_neg, mul_inv]

lemma IsGamma.mul_normPow {χ : LocalChar K} {G : MerUnits} (h : χ.IsGamma ψ G) (z : ℂ) :
    (χ * normPow K z).IsGamma ψ (G.translate z) := by
  intro _ _ μ hm f hf s hs
  rw [exponent_mul, exponent_normPow, add_comm χ.exponent, ← add_assoc, ← Complex.add_re] at hs
  rw [inv_mul_normPow, zeta_mul_normPow, zeta_mul_normPow, translate_apply,
    show 1-s + -z = 1-(s+z) by ring]
  exact h μ hm f hf (s+z) hs

section Integral
variable [MeasurableSpace K]

lemma zeta_conj {χ : LocalChar K} (hχ : χ.IsUnitary) (μ : Measure Kˣ) (f : K → ℂ) (s : ℂ) :
    χ⁻¹.zeta μ (fun x ↦ conj (f x)) (conj s) = conj (χ.zeta μ f s) := by
  rw [zeta, zeta, ← integral_conj]
  simp [integrand, coe_normPow, hχ.inv_eq_conj, ← Complex.exp_conj]

variable [BorelSpace K]

lemma zeta_neg_arg (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsMulLeftInvariant]
    (f : K → ℂ) (s : ℂ) :
    χ.zeta μ (fun x ↦ f (-x)) s = χ (-1) * χ.zeta μ f s := by
  simpa [coe_normPow, coe_modulus] using χ.zeta_scale_inv μ f s (-1)

variable [FourierInput K] {f : K → ℂ}

private lemma transform_twice (hψ : ψ ≠ 1) (hf : IsLocalSB f) :
    ψ.fourier (ψ.fourier f) = fun x ↦ f (-x) :=
  funext ((FourierInput.selfDual hψ).2 f hf)

private lemma transform_conj_transform (hψ : ψ ≠ 1) (hf : IsLocalSB f) :
    ψ.fourier (fun x ↦ conj (ψ.fourier f x)) = fun x ↦ conj (f x) := by
  funext x
  have h : ψ.fourier (ψ.fourier f) (-x) = f x := by rw [transform_twice hψ hf]; simp
  rw [← h]
  generalize ψ.fourier f = g
  have hi (z : Circle) : conj (z : ℂ) = (z : ℂ)⁻¹ := (Complex.inv_eq_conj (by simp)).symm
  simp [AddCharacter.fourier, AddCharacter.fourierWith, ← integral_conj, hi]

end Integral

namespace GammaLaw

variable [GammaLaw K]

lemma gamma_mul_normPow (χ : LocalChar K) (hψ : ψ ≠ 1) (z : ℂ) :
    (χ * normPow K z).gamma ψ = (χ.gamma ψ).translate z :=
  gamma_eq_of_isGamma (IsGamma.mul_normPow (isGamma χ hψ) z)

lemma epsilon_mul_normPow (χ : LocalChar K) (hψ : ψ ≠ 1) (z : ℂ) :
    (χ * normPow K z).epsilon ψ = (χ.epsilon ψ).translate z := by
  rw [epsilon, epsilon, gamma_mul_normPow χ hψ, inv_mul_normPow, L_mul_normPow,
    L_mul_normPow, reflect_translate, map_div, map_mul, translate_reflect, sub_eq_add_neg]

variable [FourierInput K]

lemma gamma_inv (χ : LocalChar K) (hψ : ψ ≠ 1) :
    χ.gamma ψ * (χ⁻¹.gamma ψ).reflect 1 = const (χ (-1)) := by
  borelize K
  let μ : Measure Kˣ := Measure.haar
  obtain ⟨f, ht⟩ := exists_test χ μ
  apply ext_strip χ
  intro s hs
  have h := isGamma χ⁻¹ hψ μ inferInstance (ψ.fourier f)
    (FourierInput.transform hψ ht.isLocalSB) (1-s) (dual_strip hs)
  rw [inv_inv, sub_sub_cancel, transform_twice hψ ht.isLocalSB, zeta_neg_arg,
    isGamma χ hψ μ inferInstance f ht.isLocalSB s hs, ← mul_assoc] at h
  rw [mul_apply_left (gamma_ne_zero χ hψ hs), reflect_apply, mul_comm]
  exact (mul_right_cancel₀ (ht.ne_zero hs.1) h).symm

lemma epsilon_inv (χ : LocalChar K) (hψ : ψ ≠ 1) :
    χ.epsilon ψ * (χ⁻¹.epsilon ψ).reflect 1 = const (χ (-1)) := by
  rw [← gamma_inv χ hψ, epsilon, epsilon, map_div, map_mul, inv_inv, reflect_reflect,
    sub_self, translate_zero, div_mul_div_comm, mul_mul_mul_comm,
    mul_comm χ.L, mul_div_cancel_right]

lemma norm_gamma {χ : LocalChar K} (hχ : χ.IsUnitary) (hψ : ψ ≠ 1)
    {s : ℂ} (hs : s.re = 1/2) : ‖χ.gamma ψ s‖ = 1 := by
  have hs' : s.re + χ.exponent ∈ Set.Ioo 0 1 := by
    rw [hs, (isUnitary_iff χ).mp hχ]; constructor <;> norm_num
  have he : 1-s = conj s := by apply Complex.ext <;> norm_num [hs]
  borelize K
  let μ : Measure Kˣ := Measure.haar
  obtain ⟨f, ht⟩ := exists_test χ μ
  have h := isGamma χ hψ μ inferInstance _ (FourierInput.conjugate
    (FourierInput.transform hψ ht.isLocalSB)) s hs'
  have e := zeta_conj hχ.inv μ (ψ.fourier f) (1-s)
  rw [inv_inv, show conj (1-s) = s by rw [he]; simp,
    isGamma χ hψ μ inferInstance f ht.isLocalSB s hs'] at e
  rw [transform_conj_transform hψ ht.isLocalSB, he, zeta_conj hχ, e, map_mul, ← mul_assoc] at h
  have h' : χ.gamma ψ s * conj (χ.gamma ψ s) = 1 :=
    mul_right_cancel₀ ((map_ne_zero _).mpr (ht.ne_zero hs'.1)) ((one_mul _).trans h).symm
  have hn := congrArg norm h'
  rw [norm_mul, Complex.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg (χ.gamma ψ s)]

lemma norm_epsilon {χ : LocalChar K} (hχ : χ.IsUnitary) (hψ : ψ ≠ 1)
    {s : ℂ} (hs : s.re = 1/2) : ‖χ.epsilon ψ s‖ = 1 := by
  have hs' : 0 < s.re + χ.exponent := by rw [hs, (isUnitary_iff χ).mp hχ]; norm_num
  have he : 1-s = conj s := by apply Complex.ext <;> norm_num [hs]
  have h := norm_gamma hχ hψ hs
  rw [gamma_apply χ hψ hs', he, χ.L_inv_of_isUnitary hχ, conjugate_apply, starRingEnd_self_apply,
    norm_div, norm_mul, Complex.norm_conj,
    mul_div_cancel_right₀ _ (by simpa using χ.L_ne_zero hs')] at h
  exact h

lemma norm_rootNumber {χ : LocalChar K} (hχ : χ.IsUnitary) (hψ : ψ ≠ 1) :
    ‖(χ.rootNumber ψ : ℂ)‖ = 1 := by
  rw [coe_rootNumber χ hψ]
  exact norm_epsilon hχ hψ (by simp)

end GammaLaw
end OAI.NumberTheory.Langlands.LocalChar
