module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DepthPair
import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.DepthByBalance
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.BraidContactClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.MomentClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  artinLevelAPI contactTheory prelimTheory haveGroupingKit archTheory

public theorem HaveDepthPair.proved : HaveDepthPair := by
  constructor
  intro B _ _ _ _ _ _ _ _ hm
  exact ScalarArtin.depthPair B.conjLaw hm

end OAI.NumberTheory.Langlands.FundamentalCurve
