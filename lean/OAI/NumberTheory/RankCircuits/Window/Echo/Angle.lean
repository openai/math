module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.NumberTheory.Niven

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


structure TraceAngle (p : Nat.Primes) (θ : ℝ) : Prop where
  large : 4 < p.val
  mem : θ ∈ Set.Icc 0 π
  integral : ∃ a : ℤ, 2 * √(p.val : ℝ) * cos θ = a

lemma TraceAngle.irrational {p : Nat.Primes} {θ : ℝ}
    (h : TraceAngle p θ) (hn : θ ≠ π/2) : Irrational (θ / π) := by
  rintro ⟨q, hq⟩
  have hi := (isIntegral_two_mul_cos_rat_mul_pi q).pow 2
  rw [hq, div_mul_cancel₀ _ pi_ne_zero] at hi
  have hp : (4:ℝ) < p.val := by exact_mod_cast h.large
  have hp' : (0:ℝ) < p.val := by linarith
  obtain ⟨a, ha⟩ := h.integral
  have heq : (2 * cos θ)^2 * p.val = (a:ℝ)^2 := by
    rw [← ha, mul_pow, mul_pow, mul_pow, sq_sqrt hp'.le]
    ring
  obtain ⟨k, hk⟩ := hi.exists_int_iff_exists_rat.mp ⟨(a:ℚ)^2 / p.val, by
    push_cast; exact (eq_div_iff hp'.ne').mpr heq⟩
  rw [hk, mul_comm] at heq
  have hd : (p.val : ℤ) ∣ a :=
    (Nat.prime_iff_prime_int.mp p.property).dvd_of_dvd_pow (n := 2)
      ⟨k, by exact_mod_cast heq.symm⟩
  have hb : |(a:ℝ)| < p.val :=
    calc
      _ ≤ 2 * √(p.val : ℝ) := by
        rw [← ha, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      _ < _ := by nlinarith [sq_sqrt hp'.le]
  have hd' : (p.val : ℤ) ∣ |a| := by
    rcases abs_cases a with h|h <;> simp [h.1, hd]
  have : a = 0 := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg a) (by exact_mod_cast hb) hd')
  rw [this, Int.cast_zero] at ha
  apply hn
  apply injOn_cos h.mem ⟨by positivity, by linarith [pi_pos]⟩
  rw [cos_pi_div_two]
  exact (mul_eq_zero.mp ha).resolve_left (by positivity)

lemma TraceAngle.even_of_relation {p : Nat.Primes} {θ : ℝ}
    (h : TraceAngle p θ) {j k : ℤ} (he : j + k * (θ / π) = 0) : Even k := by
  by_cases hk : k = 0
  · simp [hk]
  have : θ = π/2 := by
    by_contra hn
    refine h.irrational hn ⟨-(j:ℚ) / k, ?_⟩
    push_cast
    exact (div_eq_iff (by exact_mod_cast hk)).mpr (by linarith)
  rw [this, show π/2/π = 1/2 by field_simp] at he
  exact ⟨-j, by exact_mod_cast (show (k:ℝ) = -j + -j by linarith)⟩

end OAI.NumberTheory.RankCircuits.Window
