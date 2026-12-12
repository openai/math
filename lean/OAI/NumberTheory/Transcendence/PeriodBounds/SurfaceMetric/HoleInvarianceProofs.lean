module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.PairedHoles
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.HoleInvariance
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Mooring.holds.{«u»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Mooring.{«u»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Mooring.of_prerequisites.{«u»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)
