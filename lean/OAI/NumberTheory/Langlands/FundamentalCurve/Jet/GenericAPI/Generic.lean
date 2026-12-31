module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Packet

/-!
# Generic (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem GenericAPI.proved : GenericAPI := by
  let := PacketAPI.proved
  let := KernelAPI.proved
  let := OptimizationAPI.proved
  exact genericAPI

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
