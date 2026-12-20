module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Matrix
public import Mathlib.NumberTheory.Chebyshev

/-! Archimedean estimates and universal denominators. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas
open Chebyshev

variable {m : ℕ}

/-- Common denominator `lcm(1,…,r)`. -/
noncomputable def denom (r : ℕ) : ℤ := Nat.lcmUpto r

lemma denom_pos (r : ℕ) : 0 < denom r :=
  Int.natCast_pos.mpr (Nat.lcmUpto_pos r)

lemma padic_denom {p : ℕ} (hp : p.Prime) (r : ℕ) :
    padicValNat p (denom r).natAbs = Nat.log p r := by
  rw [denom, Int.natAbs_natCast, ← Nat.factorization_def _ hp, Nat.factorization_lcmUpto _ hp]

lemma natAbs_choose (x : ℤ) (j : ℕ) :
    ∃ n ≤ x.natAbs + j, (x < 0 ∨ (j : ℤ) ≤ x → j ≤ n) ∧
      (Ring.choose x j).natAbs = n.choose j := by
  rcases lt_or_ge x 0 with hx | hx
  · let n := (-x + j - 1).toNat
    refine ⟨n, by omega, by omega, ?_⟩
    rw [show x = - -x by simp, Ring.choose_neg, show -x + j - 1 = n by omega,
      Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs,
      one_mul, Int.natAbs_natCast]
  · let n := x.toNat
    refine ⟨n, by omega, by omega, ?_⟩
    rw [show x = n by omega, Ring.choose_natCast, Int.natAbs_natCast]

lemma choose_dvd_denom {x : ℤ} {r : ℕ} (hx : x < 0 ∨ (m : ℤ) ≤ x)
    (h : x.natAbs + m ≤ r) :
    Ring.choose x m ∣ denom r := by
  obtain ⟨n, hn, hmn, hc⟩ := natAbs_choose x m
  rw [← Int.natAbs_dvd_natAbs, hc, denom, Int.natAbs_natCast]
  exact (choose_dvd_lcmUpto (hmn hx)).trans (Finset.lcm_mono
    (Finset.Icc_subset_Icc_right (hn.trans h)))

open Real

lemma choose_exp_aux (n j : ℕ) (s : ℝ) :
    (n.choose j : ℝ) ≤ exp (n * exp (-s) + j*s) := by
  by_cases hj : j ≤ n
  · rw [exp_add, ← div_le_iff₀ (exp_pos _), div_eq_mul_inv, ← exp_neg, ← mul_neg,
      exp_nat_mul, exp_nat_mul, mul_comm]
    calc
      _ ≤ (exp (-s) + 1)^n := by
        rw [add_pow]
        simp only [one_pow, mul_one]
        exact Finset.single_le_sum (f := fun i => exp (-s)^i * n.choose i)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp [exp_nonneg]

variable {s : ℝ}

lemma abs_bin_le (hs : 0 ≤ s) {x : ℤ} (hx : |(x : ℝ)| ≤ m * exp s)
    {j : ℕ} (hj : j ≤ m) :
    |((Ring.choose x j : ℤ) : ℝ)| ≤ exp (m*(2+s)) := by
  obtain ⟨n, hn, -, hc⟩ := natAbs_choose x j
  have hn' : (n : ℝ) ≤ 2*m * exp s := calc
    _ ≤ (x.natAbs : ℝ) + j := by exact_mod_cast hn
    _ ≤ m * exp s + m * exp s := by
      simp only [Nat.cast_natAbs, Int.cast_abs]
      gcongr
      exact le_trans (by exact_mod_cast hj : (j : ℝ) ≤ m)
        (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr hs))
    _ = _ := by ring
  rw [← Int.cast_abs, ← Nat.cast_natAbs, hc]
  apply (choose_exp_aux n j s).trans
  rw [exp_le_exp, mul_add, mul_comm (m : ℝ) 2]
  apply add_le_add
  · rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact hn'
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hs

lemma abs_binM_le (hs : 0 ≤ s) {ι : Type*} (z : ι → ℤ) (i : ι)
    (hx : |(z i : ℝ)| ≤ m * exp s) (j : Fin m) :
    |(binM m z i j : ℝ)| ≤ exp (m*(2+s)) :=
  abs_bin_le hs hx j.isLt.le

lemma abs_diffM_le (i j : Fin m) :
    |(diffM m i j : ℝ)| ≤ exp m := by
  simp only [diffM_apply, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast]
  calc
    _ ≤ (2:ℝ)^i.val := by exact_mod_cast Nat.choose_le_two_pow _ _
    _ ≤ exp 1 ^ m := by
      apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) i.isLt.le).trans
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp 1]) _
    _ = _ := by rw [← exp_nat_mul, mul_one]

lemma abs_cardPoly_le (hs : 0 ≤ s) {x : ℤ} (hx : |(x : ℝ)| ≤ m * exp s)
    (j : Fin m) : |(cardPoly j x : ℝ)| ≤ exp (m*(4+s)) := by
  simp only [cardPoly, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, exp (m*(2+s)) * exp m := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (abs_bin_le hs hx i.isLt.le) (abs_diffM_le ..) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp m * (exp (m*(2+s)) * exp m) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp m]) (by positivity)
    _ = _ := by rw [← exp_add, ← exp_add]; ring_nf

lemma abs_interpM_le (hs : 0 ≤ s) {ι : Type*} (z : ι → ℤ) (i : ι)
    (hx : |(z i : ℝ)| ≤ m * exp s) (j : Fin m) :
    |(interpM m z i j : ℝ)| ≤ exp (m*(4+s)) :=
  abs_cardPoly_le hs hx j

end OAI.NumberTheory.RankCircuits.Pas
