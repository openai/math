module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NorthWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.BareHand
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DraftWager
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PortIn
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Close
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-!
# PIT closure Sea

Fully wired locally; closure over clients does not mean deps proved.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

theorem sail_forth_completes {f : Kite.Mill} : NorthWind.Works f → f.Standard := by
  exact peerPrinciple.standard

theorem openWater : OpenWater := by
  obtain ⟨_,w,_⟩ := sail_forth
  exact ⟨⟨_, sail_forth_completes w⟩⟩

theorem harborCore : HarborCore := by
  exact ⟨fun a => a.readHarbor, inletLaw.harbor, Payroll.write⟩

theorem bareHand : Bare.Hand := by
  exact @bareHand_follows openWater harborCore

theorem bidLaw : BidLaw := by
  exact draftLaw

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
