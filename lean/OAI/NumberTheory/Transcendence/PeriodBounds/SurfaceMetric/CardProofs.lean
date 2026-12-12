module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.WindowProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
