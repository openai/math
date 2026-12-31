module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.RefrainAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.RefrainLaw.RefrainProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.BerthClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

public theorem refrainLaw : RefrainLaw := by
  have := Price.InitialAPI.proved
  have := Lab.BookLaw.proved
  have := sealLaw
  have := DayLaw.proved
  have := Teller.Close.deposit
  have := Teller.Close.angle
  have := Teller.Close.berth
  have := haveSwitchgear
  have := PIT.Forge.DialLaw.proved
  exact Teller.RefrainLaw.build

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
