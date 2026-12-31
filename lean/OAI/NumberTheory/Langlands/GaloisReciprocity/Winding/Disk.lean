module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.DriveAPI.Drive
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.ColorAPI.Color
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Assembly of the disk assertion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticIntersections Arith Meters

theorem diskAPI [BT.AptAPI.{0}] [WellAPI] [SheetAPI] [ShadeAPI] [SpreadAPI]
    [DriveAPI] [ColorAPI] :
    DiskAPI where
  disk ρ hρ := by
    obtain ⟨c,hc,color⟩ := ColorAPI.shade ρ hρ
    refine ⟨c,hc,?_⟩
    intro _ B _ _ T s d N G M runs _ p K m t L D E A safe w hw hx e b J hj X Y P y Q hQ
    obtain ⟨I,V,hp,hI,hV⟩ := WellAPI.partner (runs.joint p) e X Y
    have := BTMetric.rankCC (e.Total Y)
    have := BTMetric.rankCC (e.Total (X*Y))
    refine bank hp hI.ok safe.L_pos (fun i => ?_)
    obtain ⟨C,ι,π,hm,hs,hk,hl⟩ := SheetAPI.sheet T e i
    obtain ⟨depth,passive⟩ := color runs.lift runs.screen safe e hl Q hQ
      (hV.mono le_sup_right)
    exact ⟨C,depth,hs.mem,hk,
      DriveAPI.launch runs.spindle runs.flow (runs.joint.mono le_sup_left)
        hm hs hw hx (hI.mono le_sup_left) J hj, passive⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
