module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.WinchLaw.Winch
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.WinchLaw.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BookProofClosure
import OAI.NumberTheory.Langlands.BUP.UltraClosure
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay

/-! # Winch activation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

public theorem WinchLaw.proved : WinchLaw := by
  have := Price.initialAPI_closed
  have := BUP.law_closed
  have := Lab.bookLaw
  have := sealLaw
  have := PIT.Rollout.tools
  have := haveCanvasLaw
  have := haveCastLaw
  have := DayLaw.proved
  exact WinchLaw.assembly

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
