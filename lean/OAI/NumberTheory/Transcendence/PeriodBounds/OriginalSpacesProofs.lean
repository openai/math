module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Proof.StabilizationTheorem
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CenteredTemplatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.TwoSwapProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DiskInterpolationProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpaceLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpaceLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.originalSpaceLaws_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.InterpolationSystem.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.NegligiblePermutation.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Spring.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.holds.{0, (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TwoSwap.holds)
