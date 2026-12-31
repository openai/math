module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Target
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.WildProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ReelFinal
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid
import OAI.NumberTheory.Langlands.AR.BoxesClosure
import OAI.NumberTheory.Langlands.AR.WarehouseClosure
import OAI.Logic.Langlands.Deliver
import OAI.Logic.Langlands.RealizationClosure
import OAI.NumberTheory.Langlands.IsSylv.SylvProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
Closure for existence of stages with capacity.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn

public theorem reels : ForReels := by
  have := Packet.chartAPI
  have : Packet.OrbitLaw := ⟨fun _ v => v.phaseData_valid⟩
  exact of_inputs (AR.boxesThm AR.warehouseThm)

public theorem exists_stage : Result := by
  exact to_result Packet.reelTheorem reels

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
