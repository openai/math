module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDescent
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
