module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Unique
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.UniqueProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseHall
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseRecord
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.BookClose

/-! Uniqueness closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT

theorem uniqueLaw : UniqueLaw := by
  have := haveHallLaw
  have := DayLaw.proved
  have := haveCanvasLaw
  have := haveCastLaw
  have := sealLaw
  have := Lab.BookLaw.proved
  exact prove_uniqueLaw (by intro _ K _; exact haveRecordLaw K)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
