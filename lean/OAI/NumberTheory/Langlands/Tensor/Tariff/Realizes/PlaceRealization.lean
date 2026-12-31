module

public import OAI.NumberTheory.Langlands.Place
public import Mathlib.NumberTheory.Padics.Complex

/-! # Evaluating at places -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Tariff

variable {K L : Type} [Field K] [NumberField K] [Field L]

/-- A realization of a place in a larger field for taking local prices.
Use `ℂ` at infinity or `ℂ_[p]` at finite places, or subfields thereof.
At infinity a tariff already specifies a complex embedding if it extends
the given absolute value. -/
def Realizes (τ : Tariff L) (v : Place K) (f : K →+* L) : Prop :=
  (∀ x, τ.abs (f x) = v.abv x) ∧
  ∀ w : FinPlace K, v = w →
    letI : Fact (Nat.Prime w.p.val) := ⟨w.p.property⟩
    ∃ σ : L →+* ℂ_[w.p.val], ∀ y, τ.abs y = ‖σ y‖

end OAI.NumberTheory.Langlands.Tensor.Tariff
