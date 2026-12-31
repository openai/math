module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelAttainmentAPI.LevelAttainmentAssembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI.DiagonalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireAttainClosure
import OAI.NumberTheory.Langlands.DescentClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

attribute [local instance]
  Arith.LimitsAPI.proved
  Arith.DiagonalAPI.proved
  Arith.ChargeTensorAPI.proved
  Arith.HaveTiltTrick.proved
  Arith.wireAttainAPI
  BaseDescentAPI.proved
  SingleLevelActionAPI.proved
  GermAPI.proved

public theorem LevelAttainmentAPI.proved : LevelAttainmentAPI := by
  exact LevelAttainmentAPI.of

end OAI.NumberTheory.Langlands.FundamentalCurve
