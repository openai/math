module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.HoleInvariance
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TabIsometry.holds.{«u», «v»} :
    OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TabIsometry.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TabIsometry.of_prerequisites.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{«u», «v»})
