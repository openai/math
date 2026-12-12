module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Diophantine approximation exponents

Conventions used especially for P6. A candidate system is specified by

* a predicate `P` cutting out the candidates (including required nonvanishings,
  e.g. of the approximation error);
* `height` and `error`, typically at least 1 and strictly positive respectively
  on candidates.

The ordinary exponent uses infinitely many candidates; the uniform one uses every
sufficiently large real bound on height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith
open Filter

section

variable {α : Type*} (P : α → Prop) (height error : α → ℝ)

/-- The upper and lower bounds in a minimum asymptotic `H^(-r + o(1))`.
Existence of the minimum, as opposed to infimum, is separate; typically the
candidate set at bounded height is finite. -/
def HasMinAsymptotic (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℝ in atTop,
    (∀ x, P x → height x ≤ H → H ^ (-r - ε) ≤ error x) ∧
    ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-r + ε)

/-- Ordinary exponent (strict approximation). -/
def ordinaryExponent : EReal :=
  ⨆ w : ℝ, ⨆ (_ : {x | P x ∧ error x < height x ^ (-w)}.Infinite), (w : EReal)

/-- Ordinary exponent with weak inequality for approximation. -/
def ordinaryExponentWeak : EReal :=
  ⨆ w : ℝ, ⨆ (_ : {x | P x ∧ error x ≤ height x ^ (-w)}.Infinite), (w : EReal)

/-- Uniform exponent (strict approximation). -/
def uniformExponent : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x < H ^ (-w)),
      (w : EReal)

/-- Uniform exponent with weak inequality for approximation. -/
def uniformExponentWeak : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∀ᶠ H : ℝ in atTop, ∃ x, P x ∧ height x ≤ H ∧ error x ≤ H ^ (-w)),
      (w : EReal)

end

open Polynomial

/-- Mahler's classical polynomial approximation exponent `w_d(x)`. -/
def mahlerExponent (x : ℂ) (d : ℕ) : EReal :=
  ordinaryExponent (fun f : ℤ[X] ↦ f.natDegree ≤ d ∧ aeval x f ≠ 0)
    supNorm (fun f ↦ ‖aeval x f‖)

/-- Uniform version of Mahler's polynomial approximation exponent. -/
def mahlerUniformExponent (x : ℂ) (d : ℕ) : EReal :=
  uniformExponent (fun f : ℤ[X] ↦ f.natDegree ≤ d ∧ aeval x f ≠ 0)
    supNorm (fun f ↦ ‖aeval x f‖)

/-- Asymptotic growth rate used in Mahler's classification. -/
def mahlerType (x : ℂ) : EReal :=
  limsup (fun d : ℕ ↦ mahlerExponent x d / d) atTop

def IsSNumber (x : ℂ) : Prop :=
  0 < mahlerType x ∧ mahlerType x < ⊤

def IsUNumber (x : ℂ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ mahlerExponent x d = ⊤

/-- Irrationality exponent: supremum of exponents for which there are infinitely
many denominators giving strict positive-error approximation. -/
def irrationalityExponent (x : ℝ) : EReal :=
  ⨆ w : ℝ,
    ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < n ^ (-w)),
      (w : EReal)

end OAI.NumberTheory.Transcendence.Arith
