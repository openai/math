module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.API
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Generation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ActualAlignment

/-!
# Closure: horizon by generation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open ArithmeticIntersections

theorem API.proved : API := by
  have := PNT.primeTheorem
  have := HaveTapeRank.proved
  have := Arith.EvalRank.proved
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ l m ph hd
  apply Horizon.generation ph hd
  intro p v e b _ j f g al
  apply v.actual_aligned e (logPrime_pos p).le j
  rw [sub_zero]
  exact al

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
