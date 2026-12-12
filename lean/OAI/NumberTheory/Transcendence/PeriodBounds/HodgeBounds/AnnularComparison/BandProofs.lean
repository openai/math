module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Band
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.BandProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CenteredTemplatesProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates.Heats.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates.Heats :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RetainedCoordinates.Heats.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.NegligiblePermutation.holds)
