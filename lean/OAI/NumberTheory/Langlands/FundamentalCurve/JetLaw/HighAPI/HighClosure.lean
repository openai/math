module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Estimate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRow.Row

/-!
# Closure: high bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections

theorem HighAPI.proved : HighAPI := by
  have := GermExactAPI.proved
  have := HaveTapeRow.proved
  exact high

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
