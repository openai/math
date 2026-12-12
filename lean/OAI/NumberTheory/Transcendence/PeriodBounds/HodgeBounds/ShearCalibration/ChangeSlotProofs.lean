module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLiftProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.CoverDepthLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.CoverDepthLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.coverDepthLaw_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Hull.holds)
