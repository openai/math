module

public import OAI.NumberTheory.Langlands.LatticeModifications.Backbeat
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.BackbeatProof
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.LoginClose
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.WageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem backbeat : BackbeatLaw := by
  have := deposit
  have := login
  have := Pillar.wageKit
  have := DayLaw.proved
  have := haveCastLaw
  exact Teller.backbeatLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
