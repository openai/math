module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ArchMatch
import OAI.NumberTheory.Langlands.MatchAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerOrbitAPI.TowerOrbit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI.CoverClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level

attribute [local instance]
  HaveSpectrum.proved HaveStabCompat.proved TowerOrbitAPI.proved SlopeTensor.proved
  TotalOnKit.proved EvalPointKit.proved haveGroupingKit BasedLifts.proved BasedUniqueAPI.proved
  BasedTestAPI.proved ResolutionAPI.proved_false TowerCompletionAPI.proved LevelCoverAPI.proved

public theorem HaveArchMatch.proved : HaveArchMatch := by
  exact { archMatch _ := Tower.match_of Level.hasPlacements }

end OAI.NumberTheory.Langlands.FundamentalCurve
