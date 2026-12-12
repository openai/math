module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.FiniteMonodromy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CompactSurfaces
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CoverSelection.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CoverSelection :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CoverSelection.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Boarding.holds)
