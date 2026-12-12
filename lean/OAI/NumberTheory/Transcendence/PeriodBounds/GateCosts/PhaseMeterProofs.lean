module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseMeter
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeterRealization
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.RegisterUnitsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseCostControl.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseCostControl :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PhaseCostControl.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OldUnits.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.Claims.holds)
