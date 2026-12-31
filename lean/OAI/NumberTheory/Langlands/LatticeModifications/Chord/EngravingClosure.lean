module

public import OAI.NumberTheory.Langlands.LatticeModifications.Throttle
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Etch
import OAI.NumberTheory.Langlands.BookClose

/-!
# EngravingLaw closure seam
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

theorem engravingLaw : EngravingLaw := by
  have := Lab.BookLaw.proved
  have := Price.InitialAPI.proved
  exact engraving_of_book

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
