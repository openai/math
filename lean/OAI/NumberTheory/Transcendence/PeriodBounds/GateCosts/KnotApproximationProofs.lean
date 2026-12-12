module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.KnotApproximation
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.ApproximationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformShiftsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumKnots.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumKnots :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumKnots.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.UniformThetaModification.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Edge.holds.{(0+1)})
