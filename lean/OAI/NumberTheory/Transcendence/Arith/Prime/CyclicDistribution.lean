module

public import OAI.NumberTheory.Transcendence.Arith.Prime.CyclicTests
import OAI.NumberTheory.Transcendence.Arith.Prime.CyclicDensity
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates

public section

theorem OAI.NumberTheory.Transcendence.Arith.Prime.PIT.CyclicChebotarev.holds :
    OAI.NumberTheory.Transcendence.Arith.Prime.PIT.CyclicChebotarev :=
  @OAI.NumberTheory.Transcendence.Arith.Prime.PIT.CyclicChebotarev.of_hypotheses
    (@OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory.assembled.{0})
