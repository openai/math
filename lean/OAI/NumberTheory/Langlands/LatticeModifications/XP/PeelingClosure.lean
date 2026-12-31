module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Peel.PeelVia
import OAI.NumberTheory.Langlands.LatticeModifications.Fire.ArcGap

/-!
# Peeling closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

theorem peeling : Peeling := by
  exact @Peel.peeling_of_gapKit Fire.gapKit

end OAI.NumberTheory.Langlands.LatticeModifications.XP
