module
public import Mathlib.Data.Nat.Prime.Defs

/-! XL indexed by primes of ℕ. -/

public section
namespace OAI.NumberTheory.RankCircuits.XL

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩
