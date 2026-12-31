module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Theorem
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Fire
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard.Post
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard.Echo
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.PitchProof
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid
import OAI.NumberTheory.Langlands.Prism.Fluid
import OAI.NumberTheory.Langlands.Search.BasicCompartment.Threshold
import OAI.NumberTheory.Langlands.Search.HeatProof
import OAI.NumberTheory.Langlands.Search.LowerClosure
import OAI.NumberTheory.Langlands.Search.UpperClosure
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.AR.UltraQuotClosure

/-! Single-width compression theorem closure. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

open Restr Restr.Packet Search

public theorem dawnAPI : DawnAPI := by
  have := Prism.fluidAPI
  have := lowerResults
  have := upperResults
  have := heatResults
  have := Win.roomAPI
  have := AR.ultraQuotAPI
  have := pitchAPI
  have : OrbitLaw := ⟨fun _ v => v.phaseData_valid⟩
  have := PNT.chebotarev
  have tr : ThresholdRule := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ h _ hf
    exact h.threshold hf
  exact fire (Yard.pricing tr) Yard.sound

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
