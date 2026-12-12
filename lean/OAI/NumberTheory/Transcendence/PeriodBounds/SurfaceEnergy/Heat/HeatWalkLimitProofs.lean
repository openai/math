module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkDistance
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientLiftsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Functorial.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Functorial.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Functorial.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricLaws.holds)
