module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SquareTorus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Cross.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Cross :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Cross.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
