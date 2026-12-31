module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Halo
import OAI.NumberTheory.Langlands.LatticeModifications.Cambist.Headlamp
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.KilnClosure

/-!
# Capacity crossing from Kiln
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cambist

theorem halo : Halo := by
  exact halo_of_kiln Gold.kiln

end OAI.NumberTheory.Langlands.LatticeModifications.Cambist
