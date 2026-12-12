module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRelaxation
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.WeightedArea
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatBoundaryEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatFieldEstimatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.BoundaryLawProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Wash.holds.{«u»})

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Dry.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Dry.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Dry.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Harbor.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{«u»})
