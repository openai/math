module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.API
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Proof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.HighAPI.HighClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization

/-!
# Closure: global-local jet law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections

attribute [local instance]
  Arith.EvalRank.proved Arith.SpCylAPI.proved
  GermExactAPI.proved HighAPI.proved
  CoreAPI.proved Jet.SetupAPI.proved Jet.SpecializationAPI.proved

theorem API.proved : API := by
  exact JetLaw.proof

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
