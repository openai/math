module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Wired
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Near
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# An interior uniformizer

Use the logarithmic derivative of a polynomial in j, dividing
by a weight 2 form vanishing nowhere on ℍ.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

open UpperHalfPlane ModularForm
open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open scoped Manifold

open Derivative EisensteinSeries

lemma diff_discr (τ : ℍ) : D discriminant τ = E2 τ * discriminant τ := by
  have h : discriminant = (1728 : ℂ)⁻¹ • (⇑E₄ ^ 3 - ⇑E₆ ^ 2) := by
    ext z; rw [discriminant_eq_E₄_cube_sub_E₆_sq, div_eq_inv_mul]; rfl
  have h4 := (weakE4.pow 3).holo
  have h6 := (weakE6.pow 2).holo
  rw [h, normalizedDerivOfComplex_smul _ _ (h4.sub h6),
    normalizedDerivOfComplex_sub _ _ h4 h6,
    normalizedDerivOfComplex_pow _ _ weakE4.holo, normalizedDerivOfComplex_pow _ _ weakE6.holo]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
    Pi.natCast_apply, diff_E4, diff_E6]
  norm_num; ring

lemma diff_j :
    D j = (fun _ => (-1 : ℂ)) * (⇑E₄ ^ 2 * ⇑E₆) / discriminant := by
  have h : j * discriminant = ⇑E₄ ^ 3 :=
    funext fun z => div_mul_cancel₀ _ (discriminant_ne_zero z)
  have he := congrArg D h
  rw [normalizedDerivOfComplex_mul _ _ weakJ.holo weakD.holo,
    normalizedDerivOfComplex_pow _ _ weakE4.holo] at he
  ext τ
  rw [Pi.div_apply, eq_div_iff (discriminant_ne_zero τ)]
  have h1 := congrFun h τ
  have h2 := congrFun he τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply,
    diff_discr, diff_E4] at h1 h2 ⊢
  norm_num at h2
  linear_combination h2 - E2 τ * h1

variable (K : Subfield ℂ)

lemma wired_E4 : Wired 1 K 4 E₄ := Wired.of_coeff weakE4 (overE4 K.toSubring)

lemma wired_E6 : Wired 1 K 6 E₆ := Wired.of_coeff weakE6 (overE6 K.toSubring)

lemma wired_D : Wired 1 K 12 discriminant := Wired.of_coeff weakD (overD K.toSubring)

lemma wired_j : Wired 1 K 0 j := Wired.of_coeff weakJ (overJ K.toSubring)

lemma wired_Dj : Wired 1 K 2 (D j) := by
  rw [diff_j]
  exact ((Wired.C (neg_mem (one_mem K))).mul
    (((wired_E4 K).pow 2).mul (wired_E6 K))).div (wired_D K) discriminant_ne_zero

open Polynomial (aeval)
variable {K}

lemma wired_Dj_poly {p : Polynomial ℂ} (hp : Here K p) :
    Wired 1 K 0 (face (aeval jX p)) ∧ Wired 1 K 2 (D (face (aeval jX p))) := by
  obtain ⟨p,rfl⟩ := hp.lift
  clear hp
  induction p using Polynomial.induction_on with
  | C a =>
      rw [Polynomial.map_C, Polynomial.aeval_C, face_const, normalizedDerivOfComplex_const]
      exact ⟨Wired.C a.2, Wired.zero⟩
  | add p q ip iq =>
      rw [Polynomial.map_add, map_add, (jX_light.eval _).face_add (jX_light.eval _),
        normalizedDerivOfComplex_add _ _ ip.1.weak.holo iq.1.weak.holo]
      exact ⟨ip.1.add iq.1, ip.2.add iq.2⟩
  | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, map_mul, Polynomial.aeval_X,
        (jX_light.eval _).face_mul jX_light, face_jX,
        normalizedDerivOfComplex_mul _ _ ih.1.weak.holo weakJ.holo]
      exact ⟨ih.1.mul (wired_j K), (ih.2.mul (wired_j K)).add (ih.1.mul (wired_Dj K))⟩

variable [Weighted] {N : ℕ} [NeZero N]

lemma spot_uniformizer_of_unit {u : ℍ → ℂ} (hu : Wired N K 2 u) (hn : ∀ z, u z ≠ 0)
    {τ} {x : X} (hx : x ∈ based K) (hs : 1 < spot τ x) :
    ∃ t ∈ fiber N K, spot τ t = tint := by
  obtain ⟨p,hp,hp0,h⟩ := denom_here hx
  let y := aeval jX p
  have yn : y ≠ 0 := eval_ne jX_transc hp0
  have yl : Light y := jX_light.eval _
  have yz : face y τ = 0 := by
    rw [← yl.spot_lt]
    by_contra! h'
    have h'' := one_lt_mul_of_lt_of_le hs h'
    rw [← map_mul] at h''
    exact (h.spot_le τ).not_gt h''
  obtain ⟨hw,hd⟩ := wired_Dj_poly hp
  have ym : y ∈ fiber N K := by
    rw [← yl.shape_face]
    exact (hw.level (one_dvd N)).fiber
  let g := D (face y) / u
  have hg : Wired N K 0 g := (hd.level (one_dvd N)).div hu hn
  have he : g * u = D (face y) := funext fun z => div_mul_cancel₀ _ (hn z)
  have ho := ord_D yl.holo yz
  rw [← he, ord_mul hg.weak.holo hu.weak.holo,
    (ord_eq_zero hu.weak.holo).mpr (hn τ), add_zero] at ho
  refine ⟨y / shape g, div_mem ym hg.fiber, ?_⟩
  have h1 : fade 1 = tint := pow_one tint
  have hs' : spot τ y = spot τ (shape g) * tint := by
    rw [yl.spot_eq, ← ho, fade_add, h1, (works hg.weak).light.spot_eq,
      (works hg.weak).face_shape]
  have hpos := (spot τ).pos yn
  rw [hs'] at hpos
  rw [map_div₀, hs', mul_div_cancel_left₀ _ (left_ne_zero_of_mul hpos.ne')]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
