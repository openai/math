module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# A modulus to witness sharpness in bounded-degree reconstruction
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

noncomputable section

open Polynomial

/-- Size and divisibility properties of the modulus. -/
structure Modulus (n m : ℕ) : Prop where
  pos : 0 < n
  large : 1 < m
  dvd : m ∣ 3 ^ n - 1
  proper {d : ℕ} : d ∣ n → d < n → (3 ^ d - 1) * m ∣ 3 ^ n - 1

theorem exists_modulus (n : ℕ) (hn : 0 < n) : ∃ m, Modulus n m := by
  rcases (show 1 ≤ n from hn).eq_or_lt with e | e
  · subst n
    refine ⟨2, hn, by decide, by decide, ?_⟩
    intro d hd h
    interval_cases d
    contradiction
  let m := ((cyclotomic n ℤ).eval 3).natAbs
  have hl : 3 - 1 < m := sub_one_lt_natAbs_cyclotomic_eval e (by decide)
  have hp (d) (hd : d ∣ n) (hlt : d < n) : (3 ^ d - 1) * m ∣ 3 ^ n - 1 := by
    have he (i : ℕ) : 3 ^ i - 1 = ((evalRingHom (3 : ℤ)) (X ^ i - 1)).natAbs := by
      rw [← Int.natAbs_natCast (3 ^ i - 1)]
      simp [Nat.cast_sub (show 0 < 3 ^ i by positivity)]
    rw [he, he]
    change _ * ((evalRingHom (3 : ℤ)) (cyclotomic n ℤ)).natAbs ∣ _
    rw [← Int.natAbs_mul, Int.natAbs_dvd_natAbs, ← map_mul]
    exact map_dvd _ (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩))
  exact ⟨m, hn, by omega, dvd_of_mul_left_dvd (hp 1 (one_dvd _) e), hp _⟩

variable {k : Type} [Field k]

lemma back {s : ℕ} (hs : 1 ≤ s) {c : k} (hc : c ^ (s - 1) = 1) : c ^ s = c := by
  conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ, hc, one_mul]

variable [IsAlgClosed k]

private lemma solve_gcd {A B m : ℕ} (hA : 0 < A) (h : A.gcd B * m ∣ A) (t : k) (ht : t ^ m = 1) :
    ∃ c : k, c ^ A = 1 ∧ c ^ B = t := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.gcd_pos_of_pos_left B hA)
  have ha : y ^ A = 1 := by
    obtain ⟨r, hr⟩ := h
    rw [hr, pow_mul, pow_mul, hy, ht, one_pow]
  have hne : y ≠ 0 := fun e => by simp [e, zero_pow hA.ne'] at ha
  refine ⟨y ^ (A.gcdB B), ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, zpow_mul', zpow_natCast, ha, one_zpow]
  · symm
    rw [← hy, ← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add₀ hne, zpow_mul, zpow_natCast,
      ha, one_zpow, one_mul, zpow_mul', zpow_natCast]

lemma Modulus.solve {n m : ℕ} (h : Modulus n m) (j : ℕ) (hj : 0 < j) (hjn : j < n)
    (t : k) (ht : t ^ m = 1) : ∃ c : k, c ≠ 0 ∧ c ^ (3 ^ n : ℕ) = c ∧
      c ^ (3 ^ j : ℕ) = t * c := by
  have hn : 1 < 3 ^ n := one_lt_pow₀ (by decide) h.pos.ne'
  have hA : 0 < 3 ^ n - 1 := by omega
  have hd : (3 ^ n - 1).gcd (3 ^ j - 1) * m ∣ 3 ^ n - 1 := by
    rw [Nat.pow_sub_one_gcd_pow_sub_one]
    exact h.proper (Nat.gcd_dvd_left ..) (lt_of_le_of_lt (Nat.gcd_le_right _ hj) hjn)
  obtain ⟨c, ha, hb⟩ := solve_gcd hA hd t ht
  refine ⟨c, fun e => ?_, back hn.le ha, ?_⟩
  · simp [e, zero_pow hA.ne'] at ha
  · rw [← hb, ← pow_succ, Nat.sub_add_cancel (by exact Nat.succ_le_of_lt (by positivity))]
