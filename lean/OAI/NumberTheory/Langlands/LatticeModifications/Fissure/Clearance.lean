module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Dimming
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Licenses
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Wheelbarrow
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Vendor
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Dimmer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
# Clearance

Business concluded. Depends on PIT engine (`OpenWater`).
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

theorem licenses : Licenses := by
  let := PIT.openWater
  refine ⟨fun stock sale => ?_⟩
  have h := stock.aboard.sail
  have e := sale.ticket stock h.anchor (h.protectedCut sale.squeeze)
  exact ⟨e,e.mercy stock⟩

theorem dimming : Dimming := by
  exact ⟨fun stock sale => (licenses.pay stock sale).single.dim stock⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
