module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.JointAttainment
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHolesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyReadingBounds.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyReadingBounds :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EntropyReadingBounds.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExcursions.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExitEstimate.holds)
