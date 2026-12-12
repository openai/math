module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.CoordinateTests
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LocalPrices

/-!
# Reading tests on base prices
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open Trial OAI.NumberTheory.Transcendence.Schanuel Presentation Tensor.Flat ExactCosts Arith

def fine (L : ℕ) [Fact L.Prime] (v : Profile) (step : ℝ)
    (d : Side) (c : Code) {p} (m : Mount p) {t} (Q : Warm p t) :=
  discrepancy L v step (m.wheel Q d) c

/-- Transfer of the countable criterion. -/
structure TrialRegistration : Prop where
  agrees (L : ℕ) [Fact L.Prime] (v : Profile) (step : ℝ) (c : Code)
    {p} (m : Mount p)
    (o : Wheel) {Q : Warm p o.t} (h : Matches o.fire o.price Q) :
    discrepancy L v step o c = fine L v step o.side c m Q

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
