module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MarkedGeneratorLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MarkedGeneratorLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MarkedGeneratorLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarkingLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyFiberLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MetricVelocity.Rules.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapLaws.holds)
