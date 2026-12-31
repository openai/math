module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
import OAI.NumberTheory.Langlands.LatticeModifications.AngleProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BerthClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.PierClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BillingClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.LoginClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.FairwayClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.LinkProof

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem angle : AngleLaw := by
  have := DayLaw.proved
  have := Teller.Close.deposit
  have := Teller.Close.berth
  have := Price.InitialAPI.proved
  have := Lab.BookLaw.proved
  have := sealLaw
  have := Teller.Close.pier
  have := Teller.Close.billing
  have := Teller.Close.login
  have := haveSwitchgear
  have := Teller.Close.fairway
  have := Teller.angleLinkLaw
  exact Teller.angleLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
