module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Availability
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.LimitExistence
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.InequalityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.InequalityResults
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelectionProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.LimitSupply.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.LimitSupply :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.LimitSupply.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.CentroidCosts.holds)
    (@OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.JointSelection.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.Stock.holds)
