module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import OAI.Analysis.Langlands.SchwartzExp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fourier transform of harmonic-polynomial times Gaussian

We only need powers of a linear form `l x = ⟪u,x⟫+c⟪v,x⟫`.
Use a derivative recurrence, combining directions to kill the term from
differentiating the polynomial: this vanishes since `l u + c*l v = 0`
(the isotropy condition for powers of degree greater than one).
The result constructs a Schwartz test together with its Fourier transform.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Analysis.Langlands

open Complex
open scoped FourierTransform RealInnerProductSpace Real SchwartzMap LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


private def gauss (d : ℝ) (x : E) : ℂ := exp (-(d*π*(‖x‖ : ℂ)^2))

private lemma gauss_deriv (d : ℝ) (x w : E) :
    HasDerivAt (fun t : ℝ ↦ gauss d (x+t•w))
      (gauss d x * (-(d*π*(2*⟪x,w⟫ : ℂ)))) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ x+t•w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  simpa [gauss] using
    (h.norm_sq.ofReal_comp.const_mul (d*π : ℂ)).neg.cexp

private lemma step_deriv {l : E → ℂ} {u v : E} {c : ℂ} {m : ℕ} {d : ℝ}
    {g : 𝓢(E, ℂ)}
    (hl : ∀ x, l x = ⟪x,u⟫ + c * ⟪x,v⟫)
    (hg : ∀ x, g x = l x ^ m * gauss d x) (x w : E) :
    (∂_{w} g) x =
      m * l x ^ (m-1) * l w * gauss d x +
        l x ^ m * (gauss d x * (-(d*π*(2*⟪x,w⟫ : ℂ)))) := by
  have hd : HasDerivAt (fun t : ℝ ↦ l (x+t•w)) (l w) 0 := by
    have he (t : ℝ) : l (x+t•w) = l x + t*l w := by
      simp [hl, inner_add_left, real_inner_smul_left]; ring
    simp_rw [he]
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (l w)).const_add (l x)
  rw [SchwartzMap.lineDerivOp_apply]
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  simp_rw [hg]
  simpa using! (hd.pow m).mul (gauss_deriv d x w)

private def raise (d : ℝ) (u v : E) (c : ℂ) (g : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  (-(2*d*π : ℂ))⁻¹ • (∂_{u} g + c • (∂_{v} g))

private lemma raise_apply {l : E → ℂ} {u v : E} {c : ℂ} {m : ℕ} {d : ℝ}
    {g : 𝓢(E, ℂ)} (hd : 0 < d)
    (hl : ∀ x, l x = ⟪x,u⟫ + c * ⟪x,v⟫)
    (hm : m = 0 ∨ l u + c * l v = 0)
    (hg : ∀ x, g x = l x ^ m * gauss d x) (x : E) :
    raise d u v c g x = l x ^ (m+1) * gauss d x := by
  have he : m * l x ^ (m-1) * (l u + c * l v) * gauss d x = 0 := by
    rcases hm with h|h <;> simp [h]
  simp only [raise, smul_apply, add_apply, smul_eq_mul,
    step_deriv hl hg]
  have hd' := ofReal_ne_zero.mpr hd.ne'
  have hp := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [inv_mul_eq_iff_eq_mul₀ (by simp [hd', hp])]
  rw [pow_succ]
  linear_combination he + 2*d*π * l x ^ m * gauss d x * hl x

private lemma gauss_schwartz {d : ℝ} (hd : 0 < d) :
    ∃ g : 𝓢(E, ℂ), ∀ x, g x = gauss d x := by
  refine ⟨expSchwartz (f := fun x ↦ ((-(d*π*‖x‖^2) : ℝ) : ℂ)) ?_ ?_, fun x ↦ ?_⟩
  · fun_prop
  · refine ⟨d*π, by positivity, d*π, fun x ↦ ?_⟩
    rw [ofReal_re, ← mul_one_sub]
    have h : ‖x‖ - 1 ≤ ‖x‖^2 := by nlinarith [sq_nonneg (‖x‖ - 1/2)]
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · simp [gauss]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma fourier_raise (u v : E) (c : ℂ) (g : 𝓢(E, ℂ)) {d : ℝ} (hd : 0 < d) (y : E) :
    𝓕 (raise d u v c g) (-d • y) =
      I * (⟪y,u⟫ + c * ⟪y,v⟫) * 𝓕 g (-d • y) := by
  have ht (w : E) : Function.HasTemperateGrowth (fun x ↦ ⟪x,w⟫) := by fun_prop
  simp only [raise, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    SchwartzMap.fourier_lineDerivOp_eq, add_apply, smul_apply,
    SchwartzMap.smulLeftCLM_apply (ht _), real_inner_smul_left,
    real_smul, ofReal_mul, ofReal_neg, smul_eq_mul]
  have hd' := ofReal_ne_zero.mpr hd.ne'
  have hp := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [inv_mul_eq_iff_eq_mul₀ (by simp [hd', hp])]
  ring

private lemma fourier_gauss {d : ℝ} (hd : 0 < d) (y : E) :
    𝓕 (gauss (E := E) d) (-d • y) =
      ((d : ℂ)⁻¹)^(Module.finrank ℝ E / 2 : ℂ) * gauss d y := by
  have hd' := ofReal_ne_zero.mpr hd.ne'
  have hp := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold gauss
  simp_rw [← neg_mul (↑d * (π : ℂ))]
  rw [fourier_gaussian_innerProductSpace (by simp; positivity), norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_pos hd, ofReal_mul, show π / ((d : ℂ)*π) = (d : ℂ)⁻¹ by field_simp]
  congr 2
  field_simp

lemma harmonic_fourier {d : ℝ} (hd : 0 < d) {m : ℕ} {l : E → ℂ} {u v : E} {c : ℂ}
    (hl : ∀ x, l x = ⟪x,u⟫ + c * ⟪x,v⟫)
    (hm : m ≤ 1 ∨ l u + c * l v = 0) :
    ∃ f : 𝓢(E, ℂ), (∀ x, f x = l x ^ m * exp (-(d*π*(‖x‖ : ℂ)^2))) ∧
      ∀ y, 𝓕 f (-d • y) = ((d : ℂ)⁻¹)^(Module.finrank ℝ E / 2 : ℂ) *
        (I * l y)^m * exp (-(d*π*(‖y‖ : ℂ)^2)) := by
  induction m with
  | zero =>
    obtain ⟨g, hg⟩ := gauss_schwartz (E := E) hd
    refine ⟨g, fun x ↦ by simp [hg, gauss], fun y ↦ ?_⟩
    rw [SchwartzMap.fourier_coe, show ⇑g = gauss d from funext hg, fourier_gauss hd,
      pow_zero, mul_one]
    rfl
  | succ m ih =>
    obtain ⟨g, hg₁, hg₂⟩ := ih (hm.imp_left (by omega))
    refine ⟨raise d u v c g, raise_apply hd hl (hm.imp_left (by omega)) hg₁, fun y ↦ ?_⟩
    rw [fourier_raise _ _ _ _ hd, ← hl, hg₂, pow_succ]
    ring

end OAI.NumberTheory.Langlands.LocalChar
