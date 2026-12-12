module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Expressions
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopSpec
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Paired


@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

def Paired {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (X : Pair K p ι) (ρ : qbar →+* ℂ_[p]) : Prop :=
  IsExpression (fun Y => Y.Looped ρ ∨ Y.Peaked ρ) X

def TransportTheorem : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (p : ℕ) [Fact p.Prime]
    (ρ : qbar →+* ℂ_[p])
    (ι : Type) [DecidableEq ι] [Fintype ι]
    (X : Pair K p ι),
    Paired X ρ → X.Transports ρ

end OAI.NumberTheory.Transcendence.Exponential.Transport
