module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerOrbitAPI.TowerOrbit
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.PrelimClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  TowerOrbitAPI.proved EvalPointKit.proved SlopeTensor.proved TotalOnKit.proved
  HaveSpectrum.proved prelimTheory

public theorem HaveCompact.proved : HaveCompact := by
  refine { coprime B _ := by exact B.prelim.coprime, weight B := B.prelim.weight, laws := ?_ }
  intro B _ _ _ _ L
  have h := TowerOrbitAPI.level L
  exact L.compactLaws_of h.calibrated h.toCompactPrinciple B.prelim.coprime h.wandering

end OAI.NumberTheory.Langlands.FundamentalCurve
