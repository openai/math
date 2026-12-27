module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Abel

/-!
# Quadratic Euler factors and their splitting criterion

The coefficients of $1-tX+dX^2$ recover the trace $t$ and determinant $d$, even
when $d=0$. Over any ring, this polynomial factors as
$(1-aX)(1-bX)$ if and only if $a+b=t$ and $ab=d$.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace OAI.RingTheory.Polynomial

/-- The reciprocal characteristic polynomial of a pair with trace `t` and determinant `d`. -/
def quadraticEulerFactor {R : Type*} [Ring R] (t d : R) : R[X] :=
  1 - C t * X + C d * X ^ 2

theorem eval₂_quadraticEulerFactor {R S : Type*} [Ring R] [CommRing S] (f : R →+* S)
    (x : S) (t d : R) :
    (quadraticEulerFactor t d).eval₂ f x = 1 - f t * x + f d * x ^ 2 := by
  simp only [quadraticEulerFactor, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_C]

section Ring

variable {R : Type*} [Ring R] (t d t' d' : R)

@[simp] theorem coeff_zero_quadraticEulerFactor :
    (quadraticEulerFactor t d).coeff 0 = 1 := by
  simp [quadraticEulerFactor, coeff_X_pow]

@[simp] theorem coeff_one_quadraticEulerFactor :
    (quadraticEulerFactor t d).coeff 1 = -t := by
  simp [quadraticEulerFactor, coeff_one, coeff_X_pow]

@[simp] theorem coeff_two_quadraticEulerFactor :
    (quadraticEulerFactor t d).coeff 2 = d := by
  simp [quadraticEulerFactor, coeff_one, coeff_X_pow]

@[simp] theorem quadraticEulerFactor_eq_iff :
    (quadraticEulerFactor t d = quadraticEulerFactor t' d') ↔
      t = t' ∧ d = d' := by
  constructor
  · intro h
    constructor
    · simpa only [coeff_one_quadraticEulerFactor, neg_inj] using
        congrArg (·.coeff 1) h
    · simpa only [coeff_two_quadraticEulerFactor] using congrArg (·.coeff 2) h
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp] theorem map_quadraticEulerFactor {S : Type*} [Ring S] (f : R →+* S) :
    (quadraticEulerFactor t d).map f = quadraticEulerFactor (f t) (f d) := by
  simp [quadraticEulerFactor]

end Ring

variable {R : Type*} [Ring R] (t d a b : R)

theorem quadraticEulerFactor_add_mul :
    quadraticEulerFactor (a + b) (a * b) = (1 - C a * X) * (1 - C b * X) := by
  have h : C a * X * (C b * X) = C (a * b) * X ^ 2 := by
    rw [mul_assoc, ← mul_assoc X, X_mul_C, mul_assoc (C b), ← mul_assoc, ← pow_two, map_mul]
  rw [quadraticEulerFactor, sub_mul, one_mul, mul_sub (C a * X), mul_one, h, map_add, add_mul]
  abel

theorem quadraticEulerFactor_eq_mul_iff :
    quadraticEulerFactor t d = (1 - C a * X) * (1 - C b * X) ↔
      t = a + b ∧ d = a * b := by
  rw [← quadraticEulerFactor_add_mul, quadraticEulerFactor_eq_iff]

end OAI.RingTheory.Polynomial
