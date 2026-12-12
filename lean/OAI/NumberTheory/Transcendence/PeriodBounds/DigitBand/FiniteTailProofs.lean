module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FiniteTail
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Tail
import OAI.NumberTheory.Transcendence.PeriodBounds.GateProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GateClaim.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.FiniteTailLaw.holds)
