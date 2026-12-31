module

public import OAI.NumberTheory.Langlands.LatticeModifications.YStamp
import OAI.NumberTheory.Langlands.LatticeModifications.Vane
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Paint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.BowLaw.CloseBow
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure

/-! # YStamp law closure -/

@[expose] public section

noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem YStampLaw.proved : YStampLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := DayLaw.proved
  have := Lab.BookLaw.proved
  have := PIT.gridLaw
  have := PIT.tintLaw
  have := PIT.Forge.wheelLaw
  have := FullTest.BowLaw.proved
  exact ⟨Emission.Years.Shunt.matchStamp⟩

end OAI.NumberTheory.Langlands.LatticeModifications
