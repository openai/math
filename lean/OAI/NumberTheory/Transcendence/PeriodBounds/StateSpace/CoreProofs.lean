module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Claims
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.StateLemmas
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.ReynoldsEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.Light
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreBarycenter
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreClose
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreLength
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreTailRates
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CoreTails
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreResults
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmNext.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmNext :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmNext.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.ReynoldsFact.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmBoundLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmBoundLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmBoundLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmNext.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.HeatFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WarmBoundLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LengthLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LengthLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LengthLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CloseLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformTailLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformTailLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformTailLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace.AmbientFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BaryLaw.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BaryLaw :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BaryLaw.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CloseLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LengthLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CloseLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.LengthLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformLengthLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.UniformTailLaw.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BaryLaw.holds)
