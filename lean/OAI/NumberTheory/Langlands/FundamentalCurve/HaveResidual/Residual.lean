module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Length
import OAI.NumberTheory.Langlands.FundamentalCurve.ResidualVanish
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerOrbitAPI.TowerOrbit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level

attribute [local instance]
  TowerOrbitAPI.proved HaveCompact.proved EvalPointKit.proved SlopeTensor.proved
  TotalOnKit.proved HaveSpectrum.proved

public theorem HaveResidual.proved : HaveResidual := by
  exact { vanish h := Level.vanish _ h }

end OAI.NumberTheory.Langlands.FundamentalCurve
