module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Qualification
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Twice
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Above
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Phase
import OAI.NumberTheory.Langlands.FundamentalCurve.CoverCriterionAPI.CoverCriterionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore

/-!
# Closure of Q
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith

attribute [local instance]
  CoverCriterionAPI.proved RealizeAPI.proved

theorem Qualification.proved : Qualification := by
  exact qualification Jet.CoverTheorem.proved

attribute [local instance]
  HaveTiltTrick.proved LimitsAPI.proved DiagonalAPI.proved
  TapeMap.CoreMapAPI.proved TapeMap.PhaseAPI.proved CoreAPI.proved

theorem Twice.proved : Twice := by
  exact twice Jet.PhaseTheorem.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
