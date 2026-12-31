module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn.Setup

/-!
# From beam positivity to the flag bound
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace Pair
variable {z z' : V} {U U' M : W} {x x' : ℂ →ₗ[ℝ] W}
  (P : Pair z z' U U' M x x')
include P

/-- Average simultaneous signs first. -/
lemma even_part (t u : ℂ) :
    0 ≤ ⟪U, U'⟫_ℝ + 2 * ⟪x t, x' u⟫_ℝ + ‖t‖ ^ 2 * ‖u‖ ^ 2 := by
  have h := add_nonneg (P.nonneg t u) (P.nonneg (-t) (-u))
  simp only [beam, norm_neg, map_neg, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_neg_left, inner_neg_right,
    P.orth_left, P.orth_right, real_inner_self_eq_norm_sq, P.norm_marker] at h
  linear_combination h / 2 + ⟪x t, x' u⟫_ℝ * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

lemma average (u : ℂ) :
    0 ≤ ⟪U, U'⟫_ℝ + (u * ⟪z, z'⟫_ℂ).re + ‖u‖ ^ 2 := by
  have hlin (t : ℂ) : x' t = t.re • x' 1 + t.im • x' .I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp [Complex.real_smul]
  have hi := P.even_part .I (Complex.I * u)
  have h := P.even_part 1 u
  rw [hlin] at h hi
  simp only [inner_add_right, real_inner_smul_right, Complex.I_mul_re,
    Complex.I_mul_im, norm_one, norm_mul, Complex.norm_I] at hi h
  rw [Complex.mul_re, P.cross_re, P.cross_im]
  linear_combination h / 2 + hi / 2

lemma kappa_bound :
    (‖⟪z, z'⟫_ℂ‖ / 2) ^ 2 ≤ ⟪U, U'⟫_ℝ := by
  have h := P.average (-(conj ⟪z, z'⟫_ℂ) / 2)
  rw [div_mul_eq_mul_div, neg_mul, Complex.conj_mul', Complex.div_ofNat_re,
    Complex.neg_re, ← Complex.ofReal_pow, Complex.ofReal_re, norm_div, norm_neg,
    Complex.norm_conj, Complex.norm_ofNat] at h
  linear_combination h

lemma flag_bound :
    ‖U' - U‖ ^ 2 ≤ 2 * (1 - (‖⟪z, z'⟫_ℂ‖ / 2) ^ 2) := by
  rw [norm_sub_rev, norm_sub_sq_real, P.norm_left, P.norm_right]
  linear_combination 2 * P.kappa_bound

theorem flag_le (hz : ‖z‖ ^ 2 = 2) (hz' : ‖z'‖ ^ 2 = 2) (l : Circle) :
    ‖U' - U‖ ^ 2 ≤ ‖z' - (l : ℂ) • z‖ ^ 2 := by
  have h := Complex.re_le_norm (conj (l : ℂ) * ⟪z, z'⟫_ℂ)
  rw [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul] at h
  rw [norm_sq_error hz hz']
  linear_combination P.flag_bound + 2 * h + sq_nonneg (2 - ‖⟪z, z'⟫_ℂ‖) / 2

end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
