module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspKernels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FiniteArea
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCompactification
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCusps
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCoversProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspAreaBounds.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspAreaBounds :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspAreaBounds.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspAreaBounds.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hoist.holds)
