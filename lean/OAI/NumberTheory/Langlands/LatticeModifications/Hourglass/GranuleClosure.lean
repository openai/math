module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Brace
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule.Rich
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule.Gap
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule.Shelf

/-!
# Geometry for Sands (Hourglass physical fastest comparison)

Badge admissibility of the compared cells and maps, width/leading/shelf
constraints, and supply of belts.
This is local geometry, not the rank estimates or the tester application.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

theorem Rim.proved : Rim := by
  exact {
    actual := Granule.base_actual
    pos := Granule.pos
    frame := fun l h => Granule.frame h l
    rich := Granule.rich Granule.gap
  }

theorem Bracing.proved : Bracing := by
  exact ⟨fun l h => Granule.fit h l⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
