module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.PressLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Activation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.SingleClose

/-!
# PressLaw closure

Upstream work separate.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

open PIT

theorem pressLaw [Serre.Available.{0}] : PressLaw := by
  let := Payroll.singleLaw
  exact ⟨fun a => (Press.engrave a).capsule⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
