module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import OAI.NumberTheory.Langlands.Ainf.Kernel
import OAI.ArithmeticGeometry.Langlands.PadicAlg

/-!
# Cyclotomic generator over Cp
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime]

namespace Ainf
open Tilt

@[simp] public lemma theta_frob_xi :
    theta p (Cp p) (Witt.frob (xi p)) = p := by
  have h : sharpInt (eps p) = 1 := Subtype.ext (sharp_eps p)
  simp [xi, h]

local notation "W" => AinfC p

private lemma norm_unit_p_mul (x : unitBall (Cp p)) :
    ‖(p : unitBall (Cp p)) * x‖ = (p : ℝ)⁻¹ * ‖x‖ :=
  PadicAlg.norm_p_mul (p := p) x.val

public lemma norm_coeff_xi : ‖(xi p).coeff 0‖ = (p : ℝ)⁻¹ := by
  apply le_antisymm (norm_coeff_le_of_theta_eq_zero (theta_xi p))
  let a := (xi p).coeff 0
  by_contra! ha
  change ‖a‖ < _ at ha
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdiv : (p : W) ∣ xi p - WittVector.teichmuller p a := by
    simpa [WittVector.digit_zero_eq] using WittVector.dvd_sub_sum (xi p) 1
  obtain ⟨y,hy⟩ := hdiv

  have ht : ‖theta p (Cp p) y‖ < 1 := by
    have e := congrArg (theta p (Cp p)) hy
    rw [map_sub, theta_xi, zero_sub, theta_teichmuller, map_mul, map_natCast] at e
    apply lt_of_mul_lt_mul_left _ (inv_nonneg.mpr hp.le)
    rw [mul_one, ← norm_unit_p_mul, ← e, norm_neg]
    exact lt_of_eq_of_lt (norm_sharp a.val) ha
  have ht' : ‖theta p (Cp p) (Witt.frob y)‖ < 1 := by
    rw [norm_theta_lt_one_iff] at ht ⊢
    rw [Witt.coeff_frob, norm_pow_eq]
    exact pow_lt_one₀ (norm_nonneg _) ht (Fact.out : p.Prime).ne_zero
  have h' : ‖theta p (Cp p) (Witt.frob (xi p))‖ < (p : ℝ)⁻¹ := by
    rw [sub_eq_iff_eq_add.mp hy, map_add, map_mul, map_natCast, Witt.frob_teichmuller,
      map_add, map_mul, map_natCast, theta_teichmuller]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    refine max_lt ?_ ?_
    · rw [norm_unit_p_mul]
      exact mul_lt_of_lt_one_right (inv_pos.mpr hp) ht'
    · have : ‖sharpInt (a^p)‖ = ‖a^p‖ := norm_sharp (a^p).val
      rw [this, norm_pow_eq]
      exact lt_of_le_of_lt (pow_le_of_le_one (norm_nonneg _) a.2
        (Fact.out : p.Prime).ne_zero) ha
  rw [theta_frob_xi] at h'
  exact h'.ne (PadicAlg.norm_p (A := Cp p))


public lemma generator_xi : Generator (xi p) :=
  generator_of_norm (theta_xi p) (norm_coeff_xi p)

end Ainf
namespace Tilt

public lemma depth_epsRoot_sub_one : Depth p (epsRoot p - 1) (1 / ((p : ℝ) - 1)) := by
  have hu : epsRoot p ≠ 1 := by
    intro h
    have hz := sharp_epsRoot p
    rw [h] at hz
    change sharp 1 = _ at hz
    rw [map_one] at hz
    exact (Sen.zeta_primitive p 1).ne_one (by simpa using (Fact.out : p.Prime).one_lt)
      ((algebraMap _ (Cp p)).injective (by rw [map_one, hz]))
  have e := congrArg WittVector.constantCoeff (Ainf.xi_mul p)
  have he : (Ainf.xi p).coeff 0 * (epsRoot p - 1) = (epsRoot p - 1)^p := by
    rw [sub_pow_char, one_pow, epsRoot_pow]
    rw [map_mul, map_sub, map_sub, map_one] at e
    exact e

  have hp := (Fact.out : p.Prime).one_lt
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have ht : (Ainf.xi p).coeff 0 = (epsRoot p - 1) ^ (p-1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hu)
    rw [he, ← pow_succ, Nat.sub_add_cancel hp.le]
  apply (pow_left_inj₀ (norm_nonneg _) (pRad_nonneg p _) (show p-1 ≠ 0 by omega)).mp
  rw [← norm_pow_eq, ← ht, Ainf.norm_coeff_xi]
  unfold pRad
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), Nat.cast_sub hp.le, Nat.cast_one,
    neg_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hp'.ne'), Real.rpow_neg (Nat.cast_nonneg p),
    Real.rpow_one]

public lemma depth_eps_sub_one : Depth p (eps p - 1) (p / ((p : ℝ) - 1)) := by
  simpa only [sub_pow_char, epsRoot_pow, one_pow, ← mul_div_assoc, mul_one] using
    (depth_epsRoot_sub_one p).pow p

end Tilt
end OAI.NumberTheory.Langlands
