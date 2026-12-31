module

public import OAI.NumberTheory.Langlands.ED.SquareRect
import Mathlib.Topology.Algebra.Polynomial

/-! # Hessian at quadratic contact -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper

open ED Filter Polynomial
open scoped ComplexOrder Topology

private theorem coeff_bound (p : ℂ[X]) (h0 : p.coeff 0 = 0) (a : ℂ)
    (h : ∀ t : ℝ, 2 * p.eval (t : ℂ) ≤ (t : ℂ)^2 * a) :
    2 * p.coeff 2 ≤ a := by
  let q := p.divX.divX
  have e : p = X * (X * q + C (p.coeff 1)) := by
    have h' := p.X_mul_divX_add
    rw [h0, map_zero, add_zero] at h'
    simpa [q, ← coeff_divX, X_mul_divX_add] using h'.symm
  let f (t : ℝ) := q.eval (t : ℂ) + q.eval (-(t : ℂ))
  have lim : Tendsto f (𝓝[>] 0) (𝓝 (2 * p.coeff 2)) := by
    have : Continuous f := by unfold f; fun_prop
    have : Tendsto f _ _ := this.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    simpa [f,q,← coeff_zero_eq_eval_zero, coeff_divX, two_mul] using this
  refine le_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  apply le_of_mul_le_mul_left (a := 2 * (t : ℂ)^2) _ (by exact_mod_cast show 0 < 2*t^2 by positivity)
  have h' := add_le_add (h t) (h (-t))
  rw [e] at h'
  simp only [eval_mul, eval_add, eval_C, eval_X, Complex.ofReal_neg] at h'
  unfold f
  convert h' using 1 <;> ring


variable {d : Type}

open scoped ComplexStarModule

/-- A symmetric complex bilinear form positive on the Hermitian subspace. -/
structure FormPSD (B : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ →ₗ[ℂ] ℂ) : Prop where
  sym (x y) : B x y = B y x
  nonneg (x) : star x = x → 0 ≤ B x x

theorem contact {P : Matrix d d ℂ → ℂ} (hp : Poly P) (h0 : P 0 = 0)
    (B : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ →ₗ[ℂ] ℂ) (sym : ∀ x y, B x y = B y x)
    (le : ∀ x, star x = x → 2 * P x ≤ B x x) :
    FormPSD (B - hp.hess 0) where
  sym x y := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      sym x y, hp.hess_apply, hp.hess_apply, rayHess_symm]
  nonneg x hx := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_nonneg, hp.hess_apply, hp.rayHess_diag]
    refine coeff_bound _ ?_ _ ?_
    · exact (hp.rayCoeff_zero _ _).trans h0
    intro t
    rw [(hp.line _ _).path, zero_add]
    refine (le _ (by simp [hx])).trans_eq ?_
    simp [pow_two,mul_assoc]

namespace FormPSD

variable {B : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ →ₗ[ℂ] ℂ}

theorem psd (h : FormPSD B) (x) : 0 ≤ B x (star x) := by
  have h1 := h.nonneg (x + star x) (by simp [add_comm])
  have h2 := h.nonneg (Complex.I • (x - star x)) (by simp [← smul_neg])
  refine le_of_mul_le_mul_left (a := 4) ?_ (by norm_num)
  rw [mul_zero]
  refine (add_nonneg h1 h2).trans_eq ?_
  simp only [map_add, LinearMap.add_apply, map_smul, map_sub,
    LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, h.sym (star x) x]
  linear_combination (B x x + B (star x) (star x) - 2 * B x (star x)) * Complex.I_mul_I

private theorem flat_real (h : FormPSD B) {x y} (hx : star x = x)
    (hz : B x x = 0) (hy : star y = y) : B x y = 0 := by
  have aux (t : ℝ) : 0 ≤ B y y + 2 * t * B x y := by
    refine (h.nonneg ((t:ℂ) • x + y) (by simp [hx,hy])).trans_eq ?_
    simp [hz,h.sym y x]; ring
  have h0 := aux 0
  have h1 := aux 1
  have h_im : (B x y).im = 0 := by
    have a := h0.2
    have b := h1.2
    simp at a b
    linarith
  apply Complex.ext
  · by_contra! h'
    change (B x y).re ≠ 0 at h'
    let t := (-1 - (B y y).re) / (2*(B x y).re)
    have a := (aux t).1
    simp at a
    have : t * (2*(B x y).re) = -1 - (B y y).re := div_mul_cancel₀ _ (by simp [h'])
    linarith
  · exact h_im

theorem flat (h : FormPSD B) {x} (hx : star x = x) (hz : B x x = 0) (y) : B x y = 0 := by
  rw [← realPart_add_I_smul_imaginaryPart y, map_add, map_smul,
    h.flat_real hx hz (ℜ y).property, h.flat_real hx hz (ℑ y).property]
  simp

end FormPSD

end OAI.NumberTheory.Langlands.FundamentalCurve.RankUpper
