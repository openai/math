module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Realization
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Realization
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarkingLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarkingLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarkingLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.CohomologyTheory.holds)
    (@OAI.NumberTheory.Transcendence.Betti.StiffGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.ArtinKit.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MetricVelocity.Rules.holds)
