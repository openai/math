module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ElementaryPatching
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformShifts
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CorrectionBound
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitBoundsResults
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ElementaryPatchingProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformMatrixPatching.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformMatrixPatching :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.uniformMatrixPatching_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Ledger.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixPatching.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixPatching :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.matrixPatching_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Buttons.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UnitaryFactorizations.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformMatrixPatching.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformThetaModification.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformThetaModification :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.uniformThetaModification_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixPatching.holds)
