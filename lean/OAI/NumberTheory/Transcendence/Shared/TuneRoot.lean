module

public import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Shared.ZariskiCurve
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Approximation by small algebraic integers
-/

namespace OAI.NumberTheory.Transcendence
open Complex

public theorem exists_root_near (z : ℂ) (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : qbar, IsOfFinOrder x ∧ ‖(x : ℂ) - z‖ < ε := by
  let f (x : ℝ) : ℂ := exp ((x : ℂ) * (2 * Real.pi * I))
  have hf : Continuous f := by fun_prop
  let a : ℝ := z.arg / (2 * Real.pi)
  have ha : f a = z := by
    convert norm_mul_exp_arg_mul_I z using 1
    unfold f a
    rw [hz]
    push_cast
    rw [one_mul, ← mul_assoc, div_mul_cancel₀]
    exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := a)) ε hε
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt a hδ
  rw [dist_comm] at hq
  have near := hfδ hq
  rw [ha, dist_eq_norm] at near
  have root : f q ^ q.den = 1 := by
    unfold f
    rw [← exp_nat_mul, ← mul_assoc]
    push_cast
    rw [show (q.den : ℂ) * q = q.num by exact_mod_cast q.den_mul_eq_num]
    apply exp_int_mul_two_pi_mul_I
  have ho := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, q.den_pos, root⟩
  have alg : f q ∈ qbar := mem_algebraicClosure_iff.mpr
    ((isIntegral_root ho).tower_top.isAlgebraic)
  exact ⟨⟨_, alg⟩, isOfFinOrder_iff_pow_eq_one.mpr ⟨_, q.den_pos, Subtype.ext root⟩, near⟩

private theorem chord (z : ℂ) (n : ℕ) (hn : ‖z‖ < 2 * n) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (n : ℂ) * (u + v) = z := by
  have hn' := lt_of_le_of_lt (norm_nonneg z) hn
  let t := Real.arccos (‖z‖ / (2 * n))
  have ht : 2 * n * Real.cos t = ‖z‖ := by
    rw [Real.cos_arccos, mul_div_cancel₀ _ hn'.ne']
    · exact le_trans (neg_nonpos.mpr zero_le_one) (by positivity)
    · exact ((div_lt_one hn').mpr hn).le
  have ht' : 2 * n * cos t = ‖z‖ := by
    simpa using congrArg ofReal ht
  let e := exp (z.arg * I)
  refine ⟨exp (t * I) * e, exp (((-t : ℝ) : ℂ) * I) * e,
    by simp [e], by simp only [e, norm_mul, norm_exp_ofReal_mul_I, mul_one], ?_⟩
  have ha : exp (t * I) + exp (((-t : ℝ) : ℂ) * I) = 2 * cos t := by
    rw [ofReal_neg, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    ring
  rw [← add_mul, ha, ← mul_assoc, ← mul_assoc, mul_comm (n : ℂ), ht']
  exact norm_mul_exp_arg_mul_I z

/-- Approximate a complex number by an algebraic integer whose conjugates
are bounded by its absolute value plus two. No dependence on the precision:
we allow unrestricted extension of the number field. -/
public theorem tuneRoot (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : qbar, ‖(a : ℂ) - z‖ ≤ ε ∧ IsIntegral ℤ a ∧
    ∀ σ : qbar →+* ℂ, ‖σ a‖ ≤ ‖z‖ + 2 := by
  let n := ⌊‖z‖ / 2⌋₊ + 1
  have tn : ‖z‖ < 2 * n := by
    unfold n; push_cast; linarith [Nat.lt_floor_add_one (‖z‖ / 2)]
  have sn : n * 2 ≤ ‖z‖ + 2 := by
    unfold n; push_cast
    linarith [Nat.floor_le (show 0 ≤ ‖z‖ / 2 by positivity)]
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  obtain ⟨u, v, hu, hv, huv⟩ := chord z n tn
  have h : 0 < ε / 2 / n := by positivity
  obtain ⟨x, hx, hxu⟩ := exists_root_near u hu h
  obtain ⟨y, hy, hyv⟩ := exists_root_near v hv h
  refine ⟨n * (x + y), ?_, (isIntegral_natCast n).mul
    ((isIntegral_root hx).add (isIntegral_root hy)), ?_⟩
  · push_cast
    conv_lhs => rhs; rw [← huv]
    rw [← mul_sub, norm_mul, Complex.norm_natCast, add_sub_add_comm]
    rw [lt_div_iff₀' hn] at hxu hyv
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hn.le).trans
    rw [mul_add]
    linarith
  · intro σ
    have one {a} (ha : IsOfFinOrder a) : ‖σ a‖ = 1 := by
      apply IsOfFinOrder.norm_eq_one
      obtain ⟨k, hk, hk'⟩ := ha.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [← map_pow, hk', map_one]⟩
    rw [map_mul, map_natCast, map_add, norm_mul, Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn.le) sn
    simpa [one hx, one hy, one_add_one_eq_two] using norm_add_le (σ x) (σ y)

end OAI.NumberTheory.Transcendence
