module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Defs
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Matrix Groups Deep

def InvariantVectorComparison : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] (V : Sys ⊥ n),
  Geometric comparisonPP ⊥ V →
  ∀ (p : Nat.Primes) (v : n → ℚ),
  (∀ σ, (V.rhoAdic p σ).val *ᵥ (algebraMap ℚ _ ∘ v) = algebraMap ℚ _ ∘ v) →
  ∃ w : n → ℚ,
    V.P.val *ᵥ (algebraMap ℚ ℂ ∘ v) = algebraMap ℚ ℂ ∘ w ∧
    ∀ ι, (V.ppD p ι).val *ᵥ (algebraMap ℚ _ ∘ v) = algebraMap ℚ _ ∘ w

end OAI.NumberTheory.Transcendence.MumfordTate.B
