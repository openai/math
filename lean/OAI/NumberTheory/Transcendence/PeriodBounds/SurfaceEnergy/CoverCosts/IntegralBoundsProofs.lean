module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.IntegralBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CompactSurfaces
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotalsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshesResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Buoy.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Buoy.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Buoy.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.Satin.holds.{«u»})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CuspComparison.holds.{«u»})
