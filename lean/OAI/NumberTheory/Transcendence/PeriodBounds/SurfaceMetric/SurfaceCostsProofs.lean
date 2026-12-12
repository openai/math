module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Uniformization
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PolynomialMoments
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompatibleLocalPrices.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompatibleLocalPrices :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompatibleLocalPrices.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Lub.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompatibleLocalPrices.holds)
