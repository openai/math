module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Stock
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelStock
import OAI.NumberTheory.Langlands.FundamentalCurve.LieOrbitAPI.LieOrbit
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
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LieClosure
import OAI.NumberTheory.Langlands.BaseAmbient

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  LieOrbitAPI.proved HaveTiltTrick.proved SlopeTensor.proved TotalOnKit.proved prelimTheory
  artinLevelAPI SceneAPI.proved HaveDepthPair.proved BasedLifts.proved BasedUniqueAPI.proved
  BasedTestAPI.proved ResolutionAPI.proved_false EvalPointKit.proved HaveSpectrum.proved
  TowerCompletionAPI.proved LevelCoverAPI.proved TransitionAPI.proved
  LieQuotientSeparationAPI.proved

public theorem TowerOrbitAPI.proved : TowerOrbitAPI := by
  exact { level L := levelStock L }

end OAI.NumberTheory.Langlands.FundamentalCurve
