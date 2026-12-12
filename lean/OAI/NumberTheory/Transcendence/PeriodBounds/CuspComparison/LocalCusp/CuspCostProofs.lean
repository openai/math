module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspCost
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrixProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CuspCostResults

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.Coupon.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.Coupon :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.Coupon.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Gates.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CuspPhaseLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Weld.holds.{(0+1)})
