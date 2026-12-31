module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.HomeLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseBell
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.StockLaw
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseFasten

/-! Home closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas

open PIT
open Emission

theorem haveHomeLaw : HomeLaw := by
  have := DayLaw.proved
  have := sealLaw
  have := Lab.BookLaw.proved
  have := haveFastenLaw
  exact homeLaw (by intro _ K _; exact bellProof K .direct)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
