module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitTails
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PuncturedDomainsProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Brownian.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Brownian :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.brownian_holds
    (@OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.Perron.holds)
