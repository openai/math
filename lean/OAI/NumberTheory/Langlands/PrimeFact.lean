module

public import Mathlib.Data.Nat.Prime.Defs

/-- For notation such as ℚ_[p] with p in Nat.Primes. -/
public instance OAI.NumberTheory.Langlands.factPrimesVal (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩
