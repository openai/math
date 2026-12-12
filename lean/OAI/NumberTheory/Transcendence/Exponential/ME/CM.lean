module

public import OAI.NumberTheory.Transcendence.Exponential.ME.CMSpec
import OAI.NumberTheory.Transcendence.Exponential.ME.Obstruction
import OAI.NumberTheory.Transcendence.Exponential.ME.TestDen
import OAI.NumberTheory.Transcendence.Exponential.ME.Bill

/-! # CM separation, via the auxiliary-function input

Complete the denominator checks. This yields the obstruction
needed to apply the auxiliary-function result in both CM modes.
-/

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open _root_.OAI.NumberTheory.Transcendence.Exponential.ME.Modular

open Real in
private theorem den_thm : DenTheorem := by
  intro m hm
  obtain ⟨C,hC⟩ := Den.log_den hm
  filter_upwards [eventual_shape, log_large (8 * log m) 0,
    log_large (C + log 4 * log 8) (53 * log 4)] with p hp h₁ h₂ F h Q r n
  have pos := Den.den_pos hm (8*p.d) n
  refine ⟨_, pos, ?_, Den.tests h Q r n⟩
  rw [← Real.log_le_iff_le_exp (by exact_mod_cast pos)]
  refine (hC _ _).trans ?_
  have hz : (2:ℝ) ≤ p.1 := by exact_mod_cast hp.1
  have hzz : (p.1:ℝ) ≤ (p.1:ℝ)^2 := by nlinarith
  rw [cost, mul_comm ((p.1:ℝ)^2), add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · push_cast
    rw [mul_comm (8:ℝ), mul_assoc]
    exact mul_le_mul (by exact_mod_cast hp.2.1) (by linarith)
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (by positivity)
  · unfold Param.d
    push_cast
    have hpos : 0 < (p.1:ℝ) := by linarith
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    linarith

public theorem CMSeparation.assemblyStep : Auxiliary → CMSeparation := by
  intro aux τ Ω hΩ hτ h4 h6 α
  obtain ⟨⟨s⟩,⟨t⟩⟩ := seed_cm hτ hΩ h4 h6
  have use_seed {θ : ℂ} (u : Seed θ) (hθ : θ ≠ 0) :
      Separated (θ⁻¹ * Complex.exp α) := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact aux _ hθ (obstruction den_thm hθ u) α
  constructor
  · simpa using use_seed s (one_div_ne_zero hΩ)
  · simpa only [inv_div] using use_seed t (div_ne_zero hΩ Complex.two_pi_I_ne_zero)

end OAI.NumberTheory.Transcendence.Exponential.ME
