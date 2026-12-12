module

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Scalar continuation matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Real (exp log)
open MatrixApprox

theorem norm_natCast_choose_le {R : Type*} [NormedField R] (j i : ℕ) :
    ‖(j.choose i : R)‖ ≤ exp j := by
  calc
    _ ≤ (j.choose i : ℝ) := by simpa using (norm_nsmul_le (a := (1 : R)) (n := j.choose i))
    _ ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow ..
    _ ≤ exp j := by
      rw [← mul_one (j : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _

theorem translateMat_small {R : Type*} [NormedField R] {a : R} {h : ℝ}
    (m n : ℕ) (hh : 0 ≤ h) (ha : ‖a‖ ≤ exp h) :
    MatSmall ((1 + h) * n) (translateMat m n a) := by
  intro i j
  rw [translateMat_apply, norm_mul, norm_pow]
  have hj := j.isLt.le
  refine (mul_le_mul (norm_natCast_choose_le ..) (pow_le_pow_left₀ (norm_nonneg _) ha _)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, add_mul, one_mul, mul_comm h]
  exact add_le_add (Nat.cast_le.mpr hj)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le ..).trans hj)) hh)

namespace Curves.Continuation

theorem le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]; exact Nat.le_mul_of_pos_left _ (by positivity)

theorem tau_zero {R : Type*} [CommRing R] (m : ℕ) (z : ℕ → R) :
    tau m 0 z = (1 : Matrix (Fin m) (Fin m) R) := rfl

theorem tau_succ {R : Type*} [CommRing R] (m t : ℕ) (z : ℕ → R) :
    tau m (t+1) z = tau m t (fun i => z (i+1)) *
      translateMat (len m t) (len m (t+1)) (z 1 - z 0) := rfl

theorem map_tau {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (m t : ℕ) (z : ℕ → R) :
    (tau m t z).map f = tau m t (fun i => f (z i)) := by
  induction t generalizing z with
  | zero => rw [tau_zero, tau_zero]; exact Matrix.map_one _ (map_zero f) (map_one f)
  | succ t ih =>
    rw [tau_succ, tau_succ, Matrix.map_mul, ih, ← translateMat_map, map_sub]

theorem tau_small {R : Type*} [NormedField R] (m t : ℕ) (z : ℕ → R)
    {h : ℝ} (hh : 0 ≤ h) (hz : ∀ i < t, ‖z (i+1) - z i‖ ≤ exp h) :
    MatSmall ((4 + 2*h) * len m t) (tau m t z) := by
  induction t generalizing z with
  | zero =>
    rw [tau_zero]
    exact MatSmall.one.mono (by positivity)
  | succ t ih =>
    rw [tau_succ]
    refine ((ih (fun i => z (i+1)) (fun i hi => hz _ (Nat.succ_lt_succ hi))).mul
      (translateMat_small _ _ hh (hz 0 (Nat.zero_lt_succ _)))).mono ?_
    rw [Fintype.card_fin, len, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [Real.log_le_self (Nat.cast_nonneg (len m t))]

end Curves.Continuation
end OAI.NumberTheory.Transcendence
