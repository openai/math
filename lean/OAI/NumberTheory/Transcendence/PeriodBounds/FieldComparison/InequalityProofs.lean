module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.FieldExhaustion
public import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.Inequality
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.TensorPrices
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.LimitComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Realization
import OAI.NumberTheory.Transcendence.Proofs.JointPeriods
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.GateStabilityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.HeightProofs
import OAI.NumberTheory.Transcendence.TensorRate.ProfileSpanProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.priceRealization_holds
    (@OAI.NumberTheory.Transcendence.TensorRate.Planar.holds)
    (@OAI.NumberTheory.Transcendence.TensorRate.ProfileSpan.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.Obstruction.holds)
    (@OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay.Principle.assembled)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.AdelicPriceExistence.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.AdelicPriceExistence :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.AdelicPriceExistence.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CompatibleLocalPrices.holds)
