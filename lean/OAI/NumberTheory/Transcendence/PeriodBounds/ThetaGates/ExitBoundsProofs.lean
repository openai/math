module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.JointExits
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimateProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Fleet.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Fleet :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.jointExits_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Sail.holds)
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Brownian.holds)
