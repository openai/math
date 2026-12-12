module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.LogBundle
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FiberCriteria
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.HodgeCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.FamilyMarkings
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Comparison
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Tagging.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Tagging :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Tagging.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.assembled)
    (@OAI.NumberTheory.Transcendence.MumfordTate.ArchTheory.assembled)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyFiberLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyFiberLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyFiberLaws.of_prerequisites
    (@OAI.NumberTheory.Transcendence.Geo.Mixed.assembled)
    (@OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.StiffGeometry.assembled)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Tagging.holds)
