module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Reynolds
public import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.ReynoldsRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Factor
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.ReynoldsConvergence
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientBasic
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientSteps
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientTensor
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Baffle.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Baffle :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Baffle.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.toReynoldsFact.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Baffle.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.StepLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.StepLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.StepLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.TensorLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.TensorLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.TensorLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.StepLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.TensorLaw.holds)
