module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PadicInstance

/-!
# Extending p-adic local weights to the complex field

Equip ℂ with a nonarchimedean absolute value attaining every
positive real value. The chosen embedding of the p-adic complex
numbers preserves the norm and the extended thermal prices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

/-- Nonarchimedean absolute value on ℂ attaining all positive values -/
class HasFullValueGroup extends UltrametricAbsoluteValue ℂ where
  surj (t : ℝ) : ∃ z : ℂ, ν z = Real.exp t

open Tensor UltrametricAbsoluteValue

structure LocalPriceExtension (p : ℕ) [Fact p.Prime] [UltrametricAbsoluteValue ℂ] where
  ι : ℂ_[p] →+* ℂ
  norm (z) : ν (ι z) = ‖z‖
  up {t : ℝ} (P : NonarchimedeanPrice ℂ_[p] t) : NonarchimedeanPrice ℂ t
  eq {t} (P : NonarchimedeanPrice ℂ_[p] t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (x : X → ℂ_[p]) :
    (up P).ρ L (ι ∘ x) = P.ρ L x
  congr {t} (P Q : NonarchimedeanPrice ℂ_[p] t)
    {X : Type} [Finite X] [Nonempty X] (L M : Layout Plane X)
    (h : P.ρ L = Q.ρ M) :
    (up P).ρ L = (up Q).ρ M

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

def NonarchimedeanPriceExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ _ : HasFullValueGroup, Nonempty (LocalPriceExtension p)

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
