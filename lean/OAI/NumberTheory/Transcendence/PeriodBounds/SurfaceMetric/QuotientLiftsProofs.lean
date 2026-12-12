module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MultiplicityGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
