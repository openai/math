module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Coronation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.WizardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.RingStrike
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure

/-!
# Quest closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

theorem corona [Serre.Available.{0}] : Corona := by
  exact @corona_of inferInstance Lighthouse.wizard Custodian.printingKit PIT.openWater
    PIT.shadeTools LongBridge.ringStrike

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
