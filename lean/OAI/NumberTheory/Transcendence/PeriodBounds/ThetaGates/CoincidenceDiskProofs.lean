module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceDisk
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CrossingEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceBoundsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceDiskLaws.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceDiskLaws :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.coincidenceDiskLaws_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CoincidenceEstimates.holds)
