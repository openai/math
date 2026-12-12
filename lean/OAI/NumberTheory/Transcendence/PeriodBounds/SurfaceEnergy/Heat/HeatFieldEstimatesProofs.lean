module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatBoundaryEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Window.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Window.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Window.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)
