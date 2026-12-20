module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) := PadicComplex p.val

variable (K : Type*) [Field K]

abbrev Arch := K →+* ℂ
abbrev FinEmb (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace := Σ p, FinEmb K p

end OAI.NumberTheory.RankCircuits
