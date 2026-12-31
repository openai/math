module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Nat.Prime.Defs

/-! # Time and weight of a rational prime-power in the explicit formula -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Logarithm of a rational prime. -/
def logPrime (p : Nat.Primes) : ℝ :=
  Real.log (p : ℕ)

/-- `log p^j` at `m = (p, j)`. -/
def primeTime (m : Nat.Primes × ℕ+) : ℝ :=
  (m.2 : ℕ) * logPrime m.1

/-- `p^(-j/2) log p` at `m = (p, j)`. -/
def primeWeight (m : Nat.Primes × ℕ+) : ℝ :=
  logPrime m.1 * Real.exp (-primeTime m / 2)

end OAI.NumberTheory.Langlands
