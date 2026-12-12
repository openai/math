module

public import OAI.NumberTheory.Transcendence.Arith.Scale.Defs
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod

/-! Binomial exclusion needed for exponential–Tate independence. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

def BasicExclusion : Prop :=
  ∀ (σ : Scale) (β : qbar), β ≠ 0 → ∀ m : ℤ,
    Transcendental σ.S (σ.ι (Complex.exp β / tatePeriod ^ m))

end OAI.NumberTheory.Transcendence.Exponential
