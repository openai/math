module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ReelProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.CommonClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.FoundryClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CabinetClosure

/-!
# Basic reel theorem
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

public theorem reelTheorem : ReelTheorem := by
  let := Dawn.common
  let := Dawn.dawnAPI
  let := Thick.foundryAPI
  let := Thick.FoundryAPI.basic
  let := Sight.parallelBaseReady
  exact reelProof

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
