module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseBell
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Loud
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseRecord
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.BookClose

/-! Bare Depot closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT

theorem bareDepotLaw : BareLaw := by
  have := DayLaw.proved
  have := haveCastLaw
  have := haveCanvasLaw
  have := Lab.BookLaw.proved
  have := Price.InitialAPI.proved
  refine ⟨?_⟩
  intro _ K _ c
  exact service (bellProof K c) (haveRecordLaw K c)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
