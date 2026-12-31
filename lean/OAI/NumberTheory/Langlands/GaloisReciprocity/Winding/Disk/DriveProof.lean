module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Record
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.BeamSpread
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarModel

/-!
# Active motion supply
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith Mixed Price

theorem driveAPI [BoxBranchAPI] [BT.AptAPI.{0}] [HaveGroupingKit] [SlotLossAPI] :
    DriveAPI where
  launch := by
    intro _ _ B _ _ T s d hs hd hj p w e K C i ι π hm sh hw hx X I hwit b A _
    have h := ((hs.holds hw.le).active (Set.mem_univ K)).lossSlots p
    exact sh.launch (B.p_sector ..) hw
      ((h.eval e).slotPrism h.toIsSlots ((B.prime p).canSpec.prismEval_model e X))
      (fun hr hf => flow_beam hs hd (hj p) hwit sh hm hr hf) A

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
