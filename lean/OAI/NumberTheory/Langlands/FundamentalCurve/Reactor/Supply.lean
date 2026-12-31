module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Salary

/-!
Reactor input specification in the notation of the signed moment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle Filter MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

/-- One orientation/size. -/
def Backed (μ : Measure Ω) (β : ℝ) (g T : Ω → Mat3) (h : Ω → ℝ)
    (σ : Bool) (n : ℕ) : Prop :=
  Armed β σ
    (salaryMeasure μ (signed σ n) T)
    (salary (signed σ n) g T h)
    (salaryCost μ β σ n g)

/-- Availability of reactors comparing salary to salaryCost.
Used by the signed moment final algebra. -/
def Supply (μ : Measure Ω) (β : ℝ) (g T : Ω → Mat3) (h : Ω → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ σ, Backed μ β g T h σ n

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
