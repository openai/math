module

public import OAI.NumberTheory.Transcendence.Shared.Logs
public import OAI.NumberTheory.Transcendence.Arith.Scale.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Independence with moving coefficients for logarithms, exponentials. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

def LogAIScaled.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    ∀ σ : Scale, AlgebraicIndependent σ.S (σ.ι ∘ ℓ)

def ExpOverLogScaled : Prop :=
  ∀ β : qbar, β ≠ 0 → ∀ σ : Scale,
    Transcendental ↥(σ.S ⊔ logField.map σ.ι) (σ.ι (Complex.exp β))

end OAI.NumberTheory.Transcendence.Exponential
