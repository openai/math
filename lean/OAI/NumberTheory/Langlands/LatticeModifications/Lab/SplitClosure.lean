module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stack.SplitProof
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! Splitting of books: closure. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

theorem splitLaw : SplitLaw := by
  have := BookLaw.proved
  have := DG.roofLaw
  exact Stack.solution

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
