module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspCost
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.DigitCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.DiskInterpolationProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CuspPhaseLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CuspPhaseLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp.CuspPhaseLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.InterpolationSystem.holds)
