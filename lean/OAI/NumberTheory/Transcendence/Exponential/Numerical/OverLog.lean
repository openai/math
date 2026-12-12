module

public import OAI.NumberTheory.Transcendence.Shared.Logs

/-! Exponential independence over logarithms. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

def ExpOverLog : Prop :=
  ∀ β : qbar, β ≠ 0 → Transcendental logField (Complex.exp β)

end OAI.NumberTheory.Transcendence.Exponential
