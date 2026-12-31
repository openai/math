module

public import OAI.NumberTheory.Langlands.PrimeDefs

/-! # Sparse set of omitted primes, P1 -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- Every log-moment against p^(-1/2) is finite. -/
def IsSparse (S : Set Nat.Primes) : Prop :=
  ∀ n : ℕ, Summable (fun p : S ↦ Real.exp (-logPrime p / 2) * (1 + logPrime p)^n)

end OAI.NumberTheory.Langlands
