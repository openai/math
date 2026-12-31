module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.PacketEra

/-!
# Closure: packets for smooth and height

Complete over sharp Chebotarev and the restriction theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

theorem Smooth.packet [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) :
    Smooth.PacketTheorem := by
  exact Smooth.packet_core hr

theorem Height.packet [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) :
    Height.PacketTheorem := by
  exact Height.packet_core hr

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
