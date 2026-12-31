module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform
import OAI.NumberTheory.Langlands.FundamentalCurve.TransformProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Packet
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotMoverAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers

/-! Closure module for `TransformAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem TransformAPI.proved : TransformAPI := by
  exact @transformAPI Jet.PacketAPI.proved SlotMoverAPI.proved Jet.SetupAPI.proved
    Resolutions.proved BasedLifts.proved BasedTestAPI.proved OptimizationAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
