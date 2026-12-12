module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Probe
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.GateStabilityProofs

public section

theorem OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Guarded.holds :
    OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Guarded :=
  @OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Guarded.of_prerequisites
    (@OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Primed.holds)
