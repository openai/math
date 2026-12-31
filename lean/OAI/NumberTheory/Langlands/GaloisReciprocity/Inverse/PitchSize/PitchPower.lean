module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchBound
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Pitch bounds for matrix powers -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSize

variable {E : Type*} [Field E] {p : Nat.Primes} {d e h g : ℕ} {x y : E}

open Real

public theorem mul (hx : PitchSize p d h x) (hy : PitchSize p e g y) :
    PitchSize p (d+e) (h+g) (x*y) where
  integral := by
    rw [pow_add, mul_mul_mul_comm]
    exact hx.integral.mul hy.integral
  bound σ := by
    rw [map_mul, norm_mul, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul (hx.bound σ) (hy.bound σ) (norm_nonneg _) (Real.exp_pos _).le

public theorem neg (hx : PitchSize p d h x) : PitchSize p d h (-x) where
  integral := by rw [mul_neg]; exact hx.integral.neg
  bound σ := by simpa using hx.bound σ

private theorem log_nonneg' (p : Nat.Primes) : 0 ≤ Real.log p.val :=
  Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)

public theorem mono (hx : PitchSize p d h x) (he : d ≤ e) (hg : h ≤ g) :
    PitchSize p e g x where
  integral := by
    rw [← Nat.sub_add_cancel he, pow_add, mul_assoc]
    exact ((isIntegral_natCast _).pow _).mul hx.integral
  bound σ := (hx.bound σ).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hg) (Real.rpow_nonneg (log_nonneg' p) _)))

public theorem zero : PitchSize p d h (0 : E) where
  integral := by rw [mul_zero]; exact isIntegral_zero
  bound σ := by rw [map_zero, norm_zero]; exact (Real.exp_pos _).le

public theorem one : PitchSize p d h (1 : E) := by
  apply mono _ (Nat.zero_le _) (Nat.zero_le _)
  constructor
  · rw [pow_zero, one_mul]
    exact isIntegral_one
  · simp

private theorem one_log (hp : 3 ≤ p.val) : 1 ≤ Real.log p.val :=
  (Real.le_log_iff_exp_le (by positivity)).mpr
    ((show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]).trans (by exact_mod_cast hp))

private theorem log_pow (hp : 3 ≤ p.val) : Real.log p.val ≤ Real.log p.val ^ (1.01 : ℝ) := by
  simpa using Real.rpow_le_rpow_of_exponent_le (one_log hp) (show (1 : ℝ) ≤ 1.01 by norm_num)

public theorem prime_pow (hp : 3 ≤ p.val) (n : ℕ) :
    PitchSize p 0 n ((p.val : E) ^ n) where
  integral := by rw [pow_zero, one_mul]; exact (isIntegral_natCast _).pow _
  bound σ := by
    rw [map_pow, map_natCast, norm_pow, Complex.norm_natCast, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((Real.log_le_iff_le_exp (by positivity)).mp (log_pow hp)) _

public theorem prime_pow_inv [CharZero E] (n : ℕ) :
    PitchSize p n 0 (((p.val : E) ^ n)⁻¹) where
  integral := by
    rw [mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast p.property.ne_zero))]
    exact isIntegral_one
  bound σ := by
    rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, Complex.norm_natCast,
        Nat.cast_zero, zero_mul, Real.exp_zero]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast p.property.one_lt.le))

public theorem sum (hp : 3 ≤ p.val) {n : ℕ} {f : Fin n → E}
    (hf : ∀ i, PitchSize p d h (f i)) :
    PitchSize p d (n+h) (∑ i, f i) where
  integral := by
    rw [Finset.mul_sum]
    exact IsIntegral.sum _ fun i _ => (hf i).integral
  bound σ := by
    rw [Nat.cast_add, add_mul, Real.exp_add, map_sum]
    have hn : (n : ℝ) ≤ Real.exp (n * Real.log p.val ^ (1.01 : ℝ)) := by
      calc
        _ ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
        _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right
          (Nat.cast_nonneg n) ((one_log hp).trans (log_pow hp)))
    calc
      _ ≤ ∑ i, ‖σ (f i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, Real.exp (h * Real.log p.val ^ (1.01 : ℝ)) :=
        Finset.sum_le_sum fun i _ => (hf i).bound σ
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le

variable {n : ℕ}

private theorem mat_pow (hp : 3 ≤ p.val) {M : Matrix (Fin n) (Fin n) E}
    (hM : ∀ i j, PitchSize p d h (M i j)) (m : ℕ) :
    ∀ i j, PitchSize p (d*m) ((n+h)*m) ((M ^ m) i j) := by
  induction m with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split
    · exact one
    · exact zero
  | succ m ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply,
      show d*(m+1) = d + d*m by ring, show (n+h)*(m+1) = n + (h+(n+h)*m) by ring]
    exact sum hp fun k => (hM i k).mul (ih k j)

/-- Pitch bounds on entries and traces of signed powers. -/
public theorem matrix_powers (hp : 3 ≤ p.val) {M : (Matrix (Fin n) (Fin n) E)ˣ}
    (hM : ∀ i j, PitchSize p 0 h (M.val i j))
    (hN : ∀ i j, PitchSize p d h (M.inv i j))
    {A : ℕ} (hAd : d ≤ A) (hAh : n + h ≤ A)
    (k : ℤ) :
    (∀ i j, PitchBound A p k ((M ^ k).val i j)) ∧
    PitchBound A p k (M ^ k).val.trace := by
  have he : ∀ i j, PitchSize p (d * (-k).toNat) ((n+h)*k.natAbs) ((M ^ k).val i j) := by
    cases k with
    | ofNat m => simpa using mat_pow hp hM m
    | negSucc m => simpa using mat_pow hp hN (m+1)
  have he' := Nat.mul_le_mul_right (-k).toNat hAd
  constructor
  · intro i j
    exact (he i j).mono he' (Nat.mul_le_mul hAh (Nat.le_succ _))
  · apply mono (sum hp fun i => he i i) he'
    rw [Nat.mul_succ, add_comm n ((n+h)*k.natAbs)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hAh) (by omega)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse.PitchSize
