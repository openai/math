module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Policy
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.TrimmedHeight
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-! # Scales for thermal activation

Here the exponent k may be real, tends to infinity, and is
assumed ≥2 throughout the ultrafilter's index type for convenience.
Even the fuel may vary, subject to the stated thermal conditions.
Use `ThermalSequence.fuel` in this form where possible to facilitate
instance search.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter LimitStates

variable [Digit] [OperatorBounds]

/-- Family of admissible thermal systems with k tending to infinity. -/
structure ThermalSequence (α : Type) where
  chosen : Digit.val = 2 ∨ Digit.val = 5
  U : Ultrafilter α
  fuel : α → ThermalInput
  large (i) : 2 ≤ (fuel i).k
  grows : Tendsto (fun i => (fuel i).k) U atTop
  policy (i) : (fuel i).Policy
  matchedTemperature (i) : (fuel i).MatchedTemperature
  flagTemplateLaws (i) : Fact (FlagTests.FlagTemplateLaws (fuel i).C)

attribute [instance] ThermalSequence.policy ThermalSequence.matchedTemperature ThermalSequence.flagTemplateLaws

namespace ThermalSequence

variable {α β : Type} (W : ThermalSequence α)

abbrev K : LogScale W.U := ⟨fun i => (W.fuel i).k, W.grows⟩

/-- Reindex, keeping the exact same fuel (including policy). -/
def pull {V : Ultrafilter β} (r : RK W.U V) : ThermalSequence β where
  chosen := W.chosen
  U := V
  fuel i := W.fuel (r.f i)
  large _ := W.large _
  grows := W.grows.comp r.tendsto
  policy _ := inferInstance
  matchedTemperature _ := inferInstance
  flagTemplateLaws _ := inferInstance

end ThermalSequence

end OAI.NumberTheory.Transcendence.PeriodBounds
