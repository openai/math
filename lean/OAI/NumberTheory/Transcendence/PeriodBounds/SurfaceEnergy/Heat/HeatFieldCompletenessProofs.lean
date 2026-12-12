module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldSpace
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldCompleteness
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldEstimatesProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Fields.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Fields.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Fields.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Window.holds.{«u»})
