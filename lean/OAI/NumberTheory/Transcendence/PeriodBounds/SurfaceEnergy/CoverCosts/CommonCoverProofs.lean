module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CommonCover
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CompactSurfaces
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.FiniteMonodromyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshesResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Turret.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Turret :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.Turret.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CoverSelection.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts.holds)
