module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Address

import OAI.NumberTheory.Langlands.FundamentalCurve.AddressProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor

/-! Closure for line addresses. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

public theorem HaveAddress.proved : HaveAddress := by
  let := Arith.SlopeTensor.proved
  exact ⟨fun L => L.address_of_trace⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
