module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Intervals
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAssembly
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.BaseFormCompleteAPI.FormCompleteClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.SplitLevelAPI.SplitClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

attribute [local instance]
  Transverse.BaseStrongAPI.proved
  BaseFormCompleteAPI.proved
  Arith.Resolutions.proved
  Arith.BasedLifts.proved
  LevelCoverAPI.proved
  LevelAttainmentAPI.proved
  scalarLevelAPI
  SplitLevelAPI.proved

public theorem WireIntervalAPI.proved : WireIntervalAPI := by
  exact wireIntervalAPI_of

public theorem IntervalSplitAPI.proved : IntervalSplitAPI := by
  have := WireIntervalAPI.proved
  exact intervalSplitAPI_of

end OAI.NumberTheory.Langlands.FundamentalCurve
