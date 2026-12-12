module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Gate
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.PoolClaims
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Tail
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GateClaim.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GateClaim :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GateClaim.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand.CropFacts.holds)
