module

public import OAI.NumberTheory.Transcendence.Exponential.ME.Fees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Cost of universal denominators

Sum the fees times log p. For the tail part we use convergence
of ∑ log p / p²; for the lost-block part Chebyshev's bound summed
over depth j ≤ r, applied to primes ≤ n/j.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den

open Real

private lemma tail :
    ∃ C : ℝ, ∀ n : ℕ,
      ∑ p ∈ primes n, (↑(9*n / p^2 : ℕ) : ℝ) * log p ≤ n * C := by
  let f (p : ℕ) := 1 / (p:ℝ) ^ (3/2:ℝ)
  have hf : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨18 * ∑' p, f p, fun n => ?_⟩
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hf.sum_le_tsum (primes n) (by intros; unfold f; positivity)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have h : 0 < (p:ℝ) := by exact_mod_cast (mem_primes.mp hp).2.pos
  refine (mul_le_mul (Nat.cast_div_le (m := 9*n) (n := p^2)) (Real.log_le_rpow_div h.le (by norm_num : (0:ℝ)<1/2))
    (Real.log_natCast_nonneg p) (by positivity)).trans (le_of_eq ?_)
  push_cast
  unfold f
  have e : (p:ℝ)^2 = (p:ℝ)^(1/2:ℝ) * (p:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add h, ← Real.rpow_two]
    norm_num
  rw [e]
  field_simp
  ring

private lemma loss (n r : ℕ) :
    ∑ p ∈ primes n, ((min r (n/p) : ℕ) : ℝ) * log p ≤ n * log 4 * (1 + log r) := by
  have rep (p : ℕ) : ((min r (n/p) : ℕ) : ℝ) * log p =
      ∑ j ∈ Finset.Icc 1 r, if j ≤ n/p then log p else 0 := by
    rw [← Finset.sum_filter, show (Finset.Icc 1 r).filter (· ≤ n/p) =
      Finset.Icc 1 (min r (n/p)) by ext; simp [and_assoc]]
    simp
  simp_rw [rep]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log r)
    (by positivity))
  rw [Finset.sum_comm, harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from (Finset.mem_Icc.mp hj).1)
  push_cast
  rw [← Finset.sum_filter, mul_comm (n:ℝ), mul_assoc, ← div_eq_mul_inv]
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (by positivity))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
  have prime := (mem_primes.mp hp).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨prime.pos, Nat.le_floor ?_⟩, prime⟩
  rw [le_div_iff₀ hj', mul_comm]
  exact_mod_cast (Nat.le_div_iff_mul_le prime.pos).mp h

theorem log_den {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ r n : ℕ,
      log (den m r n) ≤ r * log m + n * (C + log 4 * log r) := by
  obtain ⟨C,hC⟩ := tail
  refine ⟨log 6 + C + log 4, fun r n => ?_⟩
  have hne (p : ℕ) (hp : p ∈ primes n) : (p:ℝ)^fee p r n ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (mem_primes.mp hp).2.ne_zero)
  unfold den bill
  push_cast
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hne),
    Real.log_mul (by positivity) (by positivity), Real.log_prod hne]
  simp only [Real.log_pow, fee, Nat.cast_add]
  simp_rw [add_mul, Finset.sum_add_distrib]
  linarith [hC n, loss n r]

end OAI.NumberTheory.Transcendence.Exponential.ME.Modular.Den
