module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Imprimatur
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Press.Activation
import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Clearance
import OAI.NumberTheory.Langlands.LatticeModifications.Keel.PivotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.EarnClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.SingleClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure

/-!
# Imprimatur closure

Upstream work separate.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

open PIT

theorem imprimatur [Serre.Available.{0}] : Imprimatur := by
  let := Fissure.dimming
  let := Keel.pivotLaw
  let := Teller.Close.billing
  let := Teller.Close.earn
  let := openWater
  let := harborCore
  let := shadeTools
  let := Payroll.singleLaw
  refine ⟨fun era ready pos shines valid warm stage poise caps =>
    issue era.toMatinee ready pos shines ?_ warm stage poise caps⟩
  intro j ok
  have a := era.prelude.wages j ok _ valid
  exact ⟨Press.engrave a, a.radiance, a.powder.receives.bank.basic.eagle, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
