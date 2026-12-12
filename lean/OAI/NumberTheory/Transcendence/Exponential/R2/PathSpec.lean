module

public import OAI.NumberTheory.Transcendence.Exponential.R2.Defs
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame

/-!
# Comparison, general path setting

See separate `Spec` for loop + peak version.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.R2

open Groups Curves

/-- Comparison for arbitrary potential path systems. -/
def PathTheorem : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    PotentialPathGenerated X →
    Qualitative X ∧ Quantitative X

end OAI.NumberTheory.Transcendence.Exponential.R2
