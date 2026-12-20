module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Basic
public import OAI.NumberTheory.RankCircuits.XL.Large

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Filter

/-- The expected Euler data, defined abstractly. -/
structure Atlas where
  good : Nat.Primes → Prop
  trace : Nat.Primes → ℤ
  often : ∀ᶠ q in cofinite, good q
  hasse (q) : trace q ^ 2 ≤ 4 * (q : ℤ)
  bad (q) : ¬good q → |trace q| ≤ 1

/-- No small prime divisor. -/
def Rough (B n : ℕ) : Prop := ∀ q : Nat.Primes, q.val ∣ n → B < q.val

open Classical in
noncomputable instance (B n) : Decidable (Rough B n) := propDecidable _

namespace Atlas
variable (A : Atlas)

open Classical in
def det (q : Nat.Primes) : ℤ := if A.good q then q else 0

open Polynomial in
def poly (q : Nat.Primes) : ℤ[X] := 1 - C (A.trace q) * X + C (A.det q) * X ^ 2

def pp (q : Nat.Primes) : ℕ → ℤ
  | 0 => 1
  | 1 => A.trace q
  | k+2 => A.trace q * pp q (k+1) - A.det q * pp q k

def coeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ᶠ q : Nat.Primes, A.pp q (n.factorization q)

def cut (B n : ℕ) : ℤ := if Rough B n then A.coeff n else 0

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
