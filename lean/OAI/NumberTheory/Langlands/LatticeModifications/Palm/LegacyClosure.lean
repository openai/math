module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Legacy
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.EastWest
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Tie
import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn.Spool
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Keel.PivotClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.RFClosure

/-!
Legacy activation. Activation wiring via many closures.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

theorem legacyLaw : LegacyLaw := by
  let := PIT.Forge.DialLaw.proved
  let := Keel.pivotLaw
  let := XP.haveService
  let := XP.haveRiseLaw
  let := haveCanvasLaw
  let := haveCastLaw
  let := havePileLaw
  let := havePackLaw
  let := haveSwitchgear
  let := Teller.Close.deposit
  let := Teller.Close.billing
  let := PIT.harborCore
  let := PIT.openWater
  let := Test.rfLaw
  let := Pawn.tieLaw
  let := Pawn.flightLaw
  exact Pawn.legacyLaw_of_flight

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
