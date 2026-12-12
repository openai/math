module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CrossingEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceEstimates.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceEstimates :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.crossingEstimates_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlanarBoundaryLaws.holds)
