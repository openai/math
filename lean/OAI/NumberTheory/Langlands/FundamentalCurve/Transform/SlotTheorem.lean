module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Score
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.ScoreProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.API.Apogee
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Packet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure

/-! Closure for slot theorem. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform

open ArithmeticIntersections Arith

public theorem SlotTheorem.proved : SlotTheorem := by
  exact @slotTheorem Apogee.API.proved Jet.PacketAPI.proved OptimizationAPI.proved
    Resolutions.proved RegularResolutionAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform
