module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Eff.NumberFieldDefs

/-! # Algorithmic threshold for unramifiedness -/

public section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open Effective

class UnramAlgorithm : Prop where
  coefficients : Can (
    INPUT l : List qbar, FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
      ∀ ι : qbar →+* Qpbar p, ∀ x ∈ l, ‖ι x‖ ≤ 1 ∧ ι x ∈ unram p)
  inertia : Can (
    ALL (K : IntermediateField ℚ ℂ) [NumberField K],
      nfData K ⟶ₑ FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
        ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι)

end OAI.NumberTheory.Transcendence.Arith.Local
