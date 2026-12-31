module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Service
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.LoginClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.PierClose

/-! Closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close

public theorem deposit : DepositLaw := by
  have := DayLaw.proved
  have := PIT.Forge.DialLaw.proved
  have := Teller.Close.login
  have := Teller.Close.pier
  exact Teller.depositLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close
