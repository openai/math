module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Parlay
import OAI.NumberTheory.Langlands.LatticeModifications.HatchStadium
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial

/-! Closure for parlay clearing. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

public theorem parlayLaw : ParlayLaw := by
  have := PIT.Forge.DialLaw.proved
  have := Close.deposit
  exact Parlay.law

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
