module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.TailEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.LawsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DigitTailLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.DigitTailLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Toe.digitTailLaws_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
