module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Nat.Choose.Sum

/-! # The product rule for iterated derivations -/

@[expose] public noncomputable section

namespace OAI.RingTheory.Derivation

open Finset Module

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- The `n`-fold iterate of a derivation as a linear endomorphism. -/
def iteratedDerivation (δ : Derivation K R R) (n : ℕ) : End K R :=
  δ.toLinearMap ^ n

section
variable (δ : Derivation K R R)

@[simp] theorem iteratedDerivation_zero (x : R) : iteratedDerivation δ 0 x = x := rfl

@[simp] theorem iteratedDerivation_one (x : R) : iteratedDerivation δ 1 x = δ x := rfl

theorem iteratedDerivation_succ (i : ℕ) (x : R) : iteratedDerivation δ (i+1) x = iteratedDerivation δ i (δ x) := rfl

theorem iteratedDerivation_iter (n : ℕ) (x : R) : iteratedDerivation δ n x = δ^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (δ x)

theorem iteratedDerivation_succ' (i : ℕ) (x : R) : iteratedDerivation δ (i+1) x = δ (iteratedDerivation δ i x) := by
  rw [iteratedDerivation_iter, iteratedDerivation_iter]
  exact Function.iterate_succ_apply' _ _ _

/-- The higher Leibniz rule. -/
theorem iteratedDerivation_mul (n : ℕ) (x y : R) :
    iteratedDerivation δ n (x*y) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 * (iteratedDerivation δ ij.1 x * iteratedDerivation δ ij.2 y) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [iteratedDerivation_succ, δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, map_add, ih, ih,
      sum_antidiagonal_choose_succ_mul (fun i j => iteratedDerivation δ i x * iteratedDerivation δ j y) n]
    simp only [iteratedDerivation_succ]
    congr 1
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij, Nat.choose_symm_add]

end

end OAI.RingTheory.Derivation
