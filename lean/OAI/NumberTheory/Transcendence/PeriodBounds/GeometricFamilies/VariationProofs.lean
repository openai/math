module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Presentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Katz
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Variation.PanelComparison
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FunctorialityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredConnectionAgreement.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredConnectionAgreement :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredConnectionAgreement.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Tagging.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarkingLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyFiberLaws.holds)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.StiffGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MarkedGeneratorLaws.holds)
    (@OAI.NumberTheory.Transcendence.GeometricPeriods.Tin.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GriffithsVariation.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GriffithsVariation :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GriffithsVariation.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Tagging.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.BettiMarkingLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyFiberLaws.holds)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.StiffGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FilteredConnectionAgreement.holds)
