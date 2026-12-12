module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.Heat
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreClose
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreRate
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CloseLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CloseLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CloseLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CloseLaw.holds)
