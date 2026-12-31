module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.PointRows
import OAI.NumberTheory.Langlands.IsSylv.SylvProof
import OAI.NumberTheory.Langlands.WireRealizationClosure

/-! Closure module for `HavePointCore`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem HavePointCore.proved : HavePointCore := by
  let : HasWireRealizations.{0} := HasWireRealizations.proved
  exact rowsCore

end OAI.NumberTheory.Langlands.FundamentalCurve
