module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialCutoff
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialCutoffProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Radial.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Radial.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Radial.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
