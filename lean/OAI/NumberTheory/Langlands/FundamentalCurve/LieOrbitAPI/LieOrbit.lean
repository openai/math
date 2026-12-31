module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Stock
import OAI.NumberTheory.Langlands.FundamentalCurve.LieStock
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneAPI.Scene
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDepthPair.DepthPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.RectClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveTiltTrick.proved SlopeTensor.proved TotalOnKit.proved prelimTheory artinLevelAPI
  SceneAPI.proved HaveDepthPair.proved BasedLifts.proved BasedUniqueAPI.proved
  BasedTestAPI.proved ResolutionAPI.proved_false EvalPointKit.proved HaveLieSpectrum.proved
  rectangleTheory haveGroupingKit TransitionAPI.proved LevelCoverAPI.proved

public theorem LieOrbitAPI.proved : LieOrbitAPI := by
  exact { lie hm := lieStock hm }

end OAI.NumberTheory.Langlands.FundamentalCurve
