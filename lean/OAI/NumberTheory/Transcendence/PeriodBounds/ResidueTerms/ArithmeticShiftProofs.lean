module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ArithmeticShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueSeparation
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ShiftIdentities
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.SeparationBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms.Claims.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms.Claims :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms.Claims.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.CyclicCoordinates.Claims.holds)
