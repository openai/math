module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PolynomialSums
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTests
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.AnnularTestsProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.ThreeVolumesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdWireLawProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slides.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slides :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Slides.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PresentationLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike.Laws.holds)
