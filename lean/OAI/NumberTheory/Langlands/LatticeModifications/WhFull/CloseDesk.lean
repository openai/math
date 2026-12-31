module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Raw
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Front
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Closure

/-! # WhFull: CloseDesk -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open FullTest

public theorem deskLaw : DeskLaw := by
  have := paintLaw
  have := surfaceLaw
  have := Impeller.foilLaw
  have := paintLawL
  have := inspectLaw
  exact ⟨fun _ _ _ _ h => front h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
