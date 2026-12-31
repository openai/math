module

public import OAI.NumberTheory.Langlands.LocalTateConvergence
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.ContinuousMonoidHomApply
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tate's two-test identity

Swap the tests on the two sides of the prospective functional equation by Fubini.
Absolute convergence here uses the open strip.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open _root_.MeasureTheory
open scoped ComplexConjugate

/-- Internal inputs about Fourier transforms used to prove the local theory. -/
class FourierInput (K : Type) [NontriviallyNormedField K] [LocalFld K] : Prop where
  exists_character : ∃ ψ : AddCharacter K, ψ ≠ 1
  const_mul {f : K → ℂ} : IsLocalSB f → ∀ a : ℂ, IsLocalSB (fun x ↦ a * f x)
  conjugate {f : K → ℂ} : IsLocalSB f → IsLocalSB (fun x ↦ conj (f x))
  density [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsAddHaarMeasure]
    (μ : Measure Kˣ) [μ.IsHaarMeasure] :
    ∃ c : ℂ, ∀ f : K → ℂ, Continuous f →
      (∫ x, f x ∂ν) = c * ∫ x : Kˣ, f x * modulus K x ∂μ
  selfDual [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    ψ.SelfDual ψ.haar
  transform [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {f : K → ℂ} (hf : IsLocalSB f) : IsLocalSB (ψ.fourier f)
  scale [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (a : Kˣ) (f : K → ℂ) (x : K) :
    (ψ.scale a).fourier f x =
      Real.sqrt (modulus K a) * ψ.fourier f (a*x)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

lemma normPow_one_apply (x : Kˣ) : (normPow K 1 x : ℂ) = modulus K x := by
  rw [coe_normPow, one_mul, ← Complex.ofReal_exp, Real.exp_log (modulus_pos K x)]

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure Kˣ) [μ.IsHaarMeasure]
variable {f g : K → ℂ}

/-- Integrability with a modulus factor, also allowing multiplicative translation. -/
private lemma int_aux (hf : IsLocalSB f) (c : Kˣ) :
    Integrable (fun x : Kˣ ↦ f (c * (x:K)) * modulus K x) μ := by
  have hi := integrable_integrand (1 : LocalChar K) μ hf (s := 1) (by simp)
  have hne : (modulus K c : ℂ) ≠ 0 :=
    (show ((modulus K c : ℝ) : ℂ) ≠ 0 by exact_mod_cast (modulus_pos K c).ne')
  refine ((hi.comp_mul_left c).div_const (modulus K c : ℂ)).congr
    (ae_of_all _ fun x ↦ ?_)
  simp [integrand, normPow_one_apply]
  field_simp

variable [FourierInput K]

private lemma pair_aux (ψ : AddCharacter K)
    (hf : IsLocalSB f) (hg : IsLocalSB g) (c : Kˣ) :
    (∫ x : Kˣ, ψ.fourier f x * g (c * (x:K)) * modulus K x ∂μ) =
      ∫ x : Kˣ, ψ.fourier g x * f (c * (x:K)) * modulus K x ∂μ := by
  obtain ⟨d, hd⟩ := FourierInput.density ψ.haar μ
  let p (f g : K → ℂ) (x y : Kˣ) := (ψ (c * (y:K) * x) : ℂ) *
    ((g (c * (x:K)) * modulus K x) * (f (c * (y:K)) * modulus K y))
  have h (f g : K → ℂ) (hf : IsLocalSB f) :
      (∫ x : Kˣ, ψ.fourier f x * g (c * (x:K)) * modulus K x ∂μ) =
        (d * modulus K c) * ∫ x, ∫ y, p f g x y ∂μ ∂μ := by
    rw [← integral_const_mul]
    congr 1; funext x
    rw [AddCharacter.fourier, AddCharacter.fourierWith, hd _ (by
      have := hf.continuous; fun_prop), ← integral_mul_left_eq_self _ c]
    rw [← integral_const_mul, ← integral_mul_const, ← integral_mul_const,
      ← integral_const_mul]
    congr 1; funext y
    simp [p]
    ring
  have hi : Integrable (Function.uncurry (p f g)) (μ.prod μ) := by
    refine ((int_aux μ hg c).mul_prod (int_aux μ hf c)).mono ?_ ?_
    · have := hf.continuous
      have := hg.continuous
      unfold Function.uncurry p
      fun_prop
    · apply ae_of_all; intro xy
      dsimp only [Function.uncurry, p]
      simp
  have symm (x y : Kˣ) : p f g x y = p g f y x := by
    unfold p
    rw [mul_right_comm (c:K)]
    ring
  rw [h f g hf, h g f hg, integral_integral_swap hi]
  simp only [symm]

omit [FourierInput K] in
private lemma conv_aux {f g : Kˣ → ℂ} (h : Continuous f) (k : Continuous g)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) = ∫ c, ∫ x, f x * g (c * x) ∂μ ∂μ := by
  have hi : Integrable (Function.uncurry (fun x c ↦ f x * g (c * x))) (μ.prod μ) := by
    unfold Function.uncurry
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨ae_of_all _ (fun x ↦ (hg.comp_mul_right x).const_mul (f x)), ?_⟩
    simp only [norm_mul, integral_const_mul, integral_mul_right_eq_self (fun x ↦ ‖g x‖)]
    exact hf.norm.mul_const _
  rw [← integral_integral_swap hi]
  simp only [integral_const_mul, integral_mul_right_eq_self, integral_mul_const]

omit [MeasurableSpace K] [BorelSpace K] [FourierInput K] in
lemma dual_pos (χ : LocalChar K) (s : ℂ) :
    0 < (1-s).re + χ⁻¹.exponent ↔ s.re + χ.exponent < 1 := by
  simp only [Complex.sub_re, Complex.one_re, exponent_inv]
  constructor <;> intro h <;> linarith

/-- Tate's two-test identity in the common strip of absolute convergence. -/
lemma zeta_pair (χ : LocalChar K) {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (hf : IsLocalSB f) (hg : IsLocalSB g)
    {s : ℂ} (hs : s.re + χ.exponent ∈ Set.Ioo 0 1) :
    χ⁻¹.zeta μ (ψ.fourier f) (1-s) * χ.zeta μ g s =
      χ⁻¹.zeta μ (ψ.fourier g) (1-s) * χ.zeta μ f s := by
  have h (f g : K → ℂ) (hf : IsLocalSB f) (hg : IsLocalSB g) :
      χ⁻¹.zeta μ (ψ.fourier f) (1-s) * χ.zeta μ g s =
        ∫ c : Kˣ, (χ c * (normPow K s c : ℂ)) *
          (∫ x : Kˣ, ψ.fourier f x * g (c * (x:K)) * modulus K x ∂μ) ∂μ := by
    have hF := FourierInput.transform hψ hf
    rw [zeta, zeta, conv_aux μ (χ⁻¹.continuous_integrand hF.continuous _)
      (χ.continuous_integrand hg.continuous _)
      (χ⁻¹.integrable_integrand μ hF ((dual_pos _ _).mpr hs.2))
      (χ.integrable_integrand μ hg hs.1)]
    congr 1; funext c
    rw [← integral_const_mul]
    congr 1; funext x
    simp [integrand, sub_eq_add_neg, normPow_add, normPow_one_apply,
      ContinuousMonoidHom.inv_apply]
    field_simp
  rw [h f g hf hg, h g f hg hf]
  simp only [pair_aux μ ψ hf hg]

end OAI.NumberTheory.Langlands.LocalChar
