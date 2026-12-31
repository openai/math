module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Packet
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.RadTransferProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof

/-!
# Radix transfer

-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

attribute [local instance] PacketAPI.proved Bundle.haveQLoss TotalKit.proved

public theorem RadTransferAPI.proved : RadTransferAPI := by
  exact {
    slotLoss := fun h B => radLoss_slot h.tape B
    radWindow := fun h _ hr => h.packetLaws.radWindow hr
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
