module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDomination
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDominationLaws.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDominationLaws.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MetricDominationLaws.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompatibleLocalPrices.holds)
