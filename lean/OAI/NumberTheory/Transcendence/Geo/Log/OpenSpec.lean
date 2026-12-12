module

public import OAI.NumberTheory.Transcendence.Geo.Log.Compact

/-! # Comparison from algebraic log to algebraic ordinary -/

namespace OAI.NumberTheory.Transcendence.Geo

@[expose] public def LogOpenComparison : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (LogOpen K).Qiso

end OAI.NumberTheory.Transcendence.Geo
