module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Goldwork
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Polish
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Closure

/-!
# Closure: gilded tester comparisons
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

theorem viaFoil : FoilLaw := by
  exact _root_.OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.foilLaw

theorem goldworkLaw : GoldworkLaw := by
  have := viaFoil
  have := DG.roofLaw
  exact ⟨fun P _ _ _ h _ => (hall P h).gold⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
