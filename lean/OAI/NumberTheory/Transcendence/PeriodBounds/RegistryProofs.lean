module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FiniteRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Registry
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.GroupingLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Existence
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuityProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.CyclicCrossingProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpacesProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GlobalRecentering.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GlobalRecentering :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GlobalRecentering.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OriginalSpaceLaws.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.Claims.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.SweepEstimates.holds.{(0+1), (0+1)})
    (@OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Charge.holds.{(0+1)})
