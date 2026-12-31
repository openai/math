module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.ABI
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Redemption
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.ClaimantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.CallerXPClosure
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.CloseDesk
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.CloseSeason
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.BridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.VendorProof
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEval
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-!
# Wage: issuance
 -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

theorem openLedger : ClaimLaw ∧ AwardLaw ∧ CashierLaw ∧ VendorLaw := by
  let := claimLaw
  let := EyeYear.atlas
  let := deskLaw
  let := parleyLaw
  let := weatherLaw
  let := FullTest.paintLawLL
  let := haveCanvasLaw
  have c : CashierLaw := by
    constructor
    intro _ _ _ _ _ P p s d h
    have weather := WeatherLaw.weather P ⟨p,s,d,h⟩
    exact Currency.cashier {
      line := fun _ _ y => (h.eval _ _ y).1
      desk := DeskLaw.desk P h
      parley := ParleyLaw.parley P h
      pair := (FullTest.PaintLawLL.launch P h).2
      strict := weather.strict
      issue := weather.exists_renewal
      loose := weather.loose
      agrees := weather.agrees }
  exact ⟨claimLaw, awardLaw, c, vendorLaw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
