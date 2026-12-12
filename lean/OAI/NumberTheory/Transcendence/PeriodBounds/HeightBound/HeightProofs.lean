module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.Height
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.HeightObstructions
import OAI.NumberTheory.Transcendence.Proofs.PolynomialApproximation
import OAI.NumberTheory.Transcendence.Schanuel.Proof

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.Obstruction.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.Obstruction :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Rivet.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.ScalarCover.assembled.{0})
    (@OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.holds)
