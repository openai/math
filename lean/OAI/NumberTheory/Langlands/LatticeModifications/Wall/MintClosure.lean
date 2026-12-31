module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Mint
public import OAI.NumberTheory.Langlands.LatticeModifications.Paying

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PanelReceipt
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Syrup
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Derive
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.FringeClosure

/-!
Closure for Mint and PanelBill laws.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped Concrete
attribute [local instance] Hasse.flagAPI Hasse.powersAPI

theorem panelBillAPI (R : Roster) : PanelBillAPI R := by
  exact ⟨fun S i j => (S.panel_bill i j).1, fun S i j => (S.panel_bill i j).2⟩

theorem Shape.mintAPI (R : Roster) : Shape.MintAPI R := by
  have := Shape.Arbor.pollen R
  exact @Shape.Arbor.mintAPI R _ _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
