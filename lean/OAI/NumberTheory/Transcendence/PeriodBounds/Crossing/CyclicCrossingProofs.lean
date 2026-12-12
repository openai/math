module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCrossing
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureLattice
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CrossingIdentities
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Realization
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeConstruction
import OAI.NumberTheory.Transcendence.PeriodBounds.ElementaryActionsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakageProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ClosureTheory.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ClosureTheory :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ClosureTheory.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.Hot.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ClosureTheory.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.DisplacementTheory.holds)

theorem OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.Claims.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.Claims :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.Crossing.Claims.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.holds)
