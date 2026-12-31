module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.Peak
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch

/-!
# ZenithLaw closure
Via Peak + Bare hand and wheel.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem ZenithLaw.proved : ZenithLaw := by
  have := PIT.bareHand
  have := PIT.Forge.burstLaw
  have := PIT.openWater
  have := PIT.bareHandLaw
  have := PIT.Upper.close
  have := PIT.Forge.DialLaw.proved
  have := DG.roofLaw
  have := PIT.gridLaw
  have := PIT.Forge.wheelLaw
  have := haveSwitchgear
  exact zenithLaw

end OAI.NumberTheory.Langlands.LatticeModifications
