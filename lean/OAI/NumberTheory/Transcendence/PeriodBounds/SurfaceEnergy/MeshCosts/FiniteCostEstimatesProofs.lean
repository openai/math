module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatRelaxationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotalsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates.holds.{«u», «w»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates.{«u», «w»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FiniteCostEstimates.of_prerequisites.{«u», «w»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds.{«w»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«w»})
