module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Claims
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Devices
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.BakerFacts.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.BakerFacts :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.BakerFacts.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropLaw.holds)
