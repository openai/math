module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.LinearCombination

/-! Growth of coefficients. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

namespace Atlas
variable (A : Atlas)

theorem trace_bound (q : Nat.Primes) : |(A.trace q : ℝ)| ≤ 2 * √(q : ℝ) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  norm_num
  exact_mod_cast A.hasse q

private theorem invariant (q : Nat.Primes) (k : ℕ) :
    (A.pp q (k+1)) ^ 2 - A.trace q * A.pp q (k+1) * A.pp q k + A.det q * (A.pp q k)^2 =
      A.det q ^ (k+1) := by
  induction k with
  | zero =>
    rw [pp_one, pp_zero]
    ring
  | succ k ih =>
    rw [pow_succ (A.det q) (k+1), ← ih, pp]
    ring

theorem pp_midpoint (q : Nat.Primes) (h : A.good q) (k : ℕ) :
    |(A.pp q (k+1) : ℝ) - A.trace q / (2 : ℝ) * A.pp q k| ≤ √(q : ℝ) ^ (k+1) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, pow_right_comm,
    Real.sq_sqrt (by positivity)]
  have he := congrArg (Int.cast (R := ℝ)) (invariant A q k)
  rw [det, ite_eq_left h] at he
  push_cast at he
  have ht : (A.trace q : ℝ)^2 ≤ 4 * (q : ℝ) := by exact_mod_cast A.hasse q
  linear_combination he + ((A.pp q k : ℝ)^2 / 4) * ht

theorem pp_bad (q) (h : ¬A.good q) (k : ℕ) : A.pp q k = A.trace q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [pp, ih, det, ite_eq_right h, zero_mul, sub_zero, ← pow_succ']

theorem pp_bound (q : Nat.Primes) (k : ℕ) :
    |(A.pp q k : ℝ)| ≤ (k + 1 : ℝ) * √(q : ℝ) ^ k := by
  by_cases h : A.good q
  · induction k with
    | zero => simp
    | succ k ih =>
      let s := (A.trace q : ℝ) / 2
      have hs : |s| ≤ √(q : ℝ) := by
        unfold s
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [A.trace_bound q]
      calc
        _ ≤ |(A.pp q (k+1) : ℝ) - s * A.pp q k| + |s * A.pp q k| := by
          exact le_trans (by rw [sub_add_cancel]) (abs_add_le ..)
        _ ≤ _ + √(q : ℝ) * ((k+1:ℝ) * √(q : ℝ)^k) := add_le_add (A.pp_midpoint q h k) <| by
          rw [abs_mul]
          exact mul_le_mul hs ih (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by rw [pow_succ, Nat.cast_succ]; ring
  · have ht : |(A.trace q : ℝ)| ≤ 1 := by exact_mod_cast A.bad q h
    rw [A.pp_bad q h, Int.cast_pow, abs_pow]
    exact (pow_le_one₀ (abs_nonneg _) ht).trans (one_le_mul_of_one_le_of_one_le
      (by simp) (one_le_pow₀ (Real.one_le_sqrt.mpr (by exact_mod_cast q.2.one_le))))

theorem coeff_bound (n : ℕ) :
    |(A.coeff n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    let q : Nat.Primes := ⟨p, hp⟩
    have hs : √((p:ℝ) ^ k) = √(p : ℝ) ^ k := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by positivity),
        pow_right_comm (√(p : ℝ)), Real.sq_sqrt (by positivity)]
    rw [show A.coeff (p ^ k) = A.pp q k from A.coeff_pp q k,
      ← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp,
      Nat.cast_pow, hs, Nat.cast_add, Nat.cast_one]
    exact A.pp_bound ..
  | coprime a b _ _ h hi hj =>
    rw [A.coeff_mul h, Int.cast_mul, abs_mul, h.card_divisors_mul, Nat.cast_mul, Nat.cast_mul,
      Real.sqrt_mul (by positivity), mul_mul_mul_comm _ _ (√(a : ℝ))]
    exact mul_le_mul hi hj (abs_nonneg _) (by positivity)

theorem coeff_growth (n : ℕ) : |A.coeff n| ≤ (n : ℤ)^2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hu : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h : |(A.coeff n : ℝ)| ≤ (n : ℝ)^2 := (A.coeff_bound n).trans <| by
    rw [sq]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact_mod_cast Nat.card_divisors_le_self n
    · rw [Real.sqrt_le_iff]
      exact ⟨by positivity, le_self_pow₀ hu (by decide)⟩
  exact_mod_cast h

theorem cut_growth (B n : ℕ) : |A.cut B n| ≤ (n : ℤ)^2 := by
  rw [cut]
  split
  · exact A.coeff_growth n
  · rw [abs_zero]; exact sq_nonneg _

theorem trace_excludes (q : Nat.Primes) : A.trace q ≠ q + (1 : ℤ) := by
  intro h
  have hs := A.hasse q
  rw [h] at hs
  have : (2:ℤ) ≤ q := by exact_mod_cast q.2.two_le
  nlinarith

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
