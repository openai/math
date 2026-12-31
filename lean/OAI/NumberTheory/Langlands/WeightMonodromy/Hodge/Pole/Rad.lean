module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Fault
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Mix
public import Mathlib.RingTheory.Binomial
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Moment polynomials

The coefficients of q(Z)(1+Z)^X.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open Module Module.End Polynomial Finset

variable {K : Type} [Field K] [CharZero K]

def rad (q : ℕ → K) (k : ℕ) : K[X] :=
  ∑ i ∈ range (k+1), q (k-i) • Ring.choose X i

/-- Coefficients of (1+Z)^l. -/
def newton (l : ℕ) (k : ℕ) : K :=
  l.choose k

variable (q : ℕ → K)

lemma rad_succ (k : ℕ) :
    aeval (X+1 : K[X]) (rad q (k+1)) = rad q k + rad q (k+1) := by
  unfold rad
  rw [sum_range_succ' _ (k+1)]
  simp only [map_add, map_sum, map_smul, Ring.map_choose, aeval_X, Ring.choose_succ_succ,
    Ring.choose_zero_right, map_one, smul_add, sum_add_distrib, Nat.succ_sub_succ_eq_sub]
  exact add_assoc ..

lemma aeval_rad (a : K) (k : ℕ) :
    aeval a (rad q k) = ∑ i ∈ range (k+1), q (k-i) * Ring.choose a i := by
  simp only [rad, map_sum, map_smul, Ring.map_choose, aeval_X, smul_eq_mul]

lemma aeval_newton (l : ℕ) (a : K) (k : ℕ) :
    aeval a (rad (newton (K := K) l) k) = Ring.choose (a+l) k := by
  rw [aeval_rad, Ring.add_choose_eq k (Commute.all ..),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [Ring.choose_natCast, mul_comm]
  rfl

lemma rad_spike (n : ℕ) :
    rad (K := K) (spike n) n = 1 := by
  unfold rad
  rw [sum_eq_single 0]
  · simp [spike]
  · intro b hb hb'
    rw [mem_range] at hb
    rw [spike, ite_eq_right (by omega), zero_smul]
  · simp

/-- Zeros at 0,…,J-1 ensure the top J coefficients (through N) vanish. -/
lemma skip_top (N J : ℕ) (hj : J ≤ N)
    (h : ∀ i < J, aeval (i : K) (rad q N) = 0) (r : ℕ) (hr : N-J < r) (hr' : r ≤ N) :
    q r = 0 := by
  suffices ∀ i < J, q (N-i) = 0 by
    simpa [Nat.sub_sub_self hr'] using this (N-r) (by omega)
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    specialize h i hi
    rw [aeval_rad, sum_eq_single i, Ring.choose_natCast, Nat.choose_self,
      Nat.cast_one, mul_one] at h
    · exact h
    · intro l _ hn
      rcases hn.lt_or_gt with hlt|hgt
      · rw [ih l hlt (hlt.trans hi), zero_mul]
      · rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · rw [mem_range]; omega

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (A : End K V) (B : End K W)

omit [CharZero K] in
lemma aeval_natural (f : V →ₗ[K] W) (h : ∀ x, B (f x) = f (A x))
    (p : K[X]) (x : V) :
    aeval B p (f x) = f (aeval A p x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C c => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), aeval_X, aeval_X,
      mul_apply, mul_apply, h, ih]

def wave (q : ℕ → K) (k : ℕ) : End K V :=
  aeval A (rad q k)

lemma wave_natural (f : V →ₗ[K] W) (h : ∀ x, B (f x) = f (A x))
    (k : ℕ) (x : V) :
    wave B q k (f x) = f (wave A q k x) :=
  aeval_natural A B f h _ _

lemma wave_eigen (k : ℕ) {x : V} {a : K} (hx : A x = a • x) :
    wave A q k x = aeval a (rad q k) • x := by
  rw [wave, aeval_apply_of_mem_apply_eq_smul hx]
  rfl

lemma wave_succ (f : V →ₗ[K] W) (h : ∀ x, B (f x) = f (A x) + f x)
    (k : ℕ) (x : V) :
    wave B q (k+1) (f x) =
      f (wave A q k x) + f (wave A q (k+1) x) := by
  have h₁ : ∀ x, B (f x) = f ((aeval A (X+1 : K[X])) x) := by simp [h]
  unfold wave
  rw [aeval_natural _ _ f h₁, aeval_algHom_apply, rad_succ,
    map_add, LinearMap.add_apply, map_add]

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
