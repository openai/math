module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.TemperatureLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalLimitProof
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.TemperatureLimitProof
import OAI.NumberTheory.Transcendence.PeriodBounds.RegisterUnitsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLimitsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLimitsResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.DigitLimitLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.DigitLimitLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.of_prerequisites

theorem OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureLimits.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureLimits.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureLimits.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterLim.holds.{0, (0+1), «u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CenterMap.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OldUnits.holds)
