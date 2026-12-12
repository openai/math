module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Claims
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropDiameter
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropFit
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropSwap
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropTail
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.DiameterLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.DiameterLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.DiameterLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailBoundLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailBoundLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailBoundLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.DiameterLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.DiameterLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.TailBoundLaw.holds)
