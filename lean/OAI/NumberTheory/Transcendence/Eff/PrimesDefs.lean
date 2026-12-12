module

public import OAI.NumberTheory.Transcendence.Eff.Data
public import Mathlib.Data.Nat.Prime.Defs

/-! Prime numbers, represented by naturals. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

instance : ERep Nat.Primes := .via fun p => (p : ℕ)

end OAI.NumberTheory.Transcendence.Effective
