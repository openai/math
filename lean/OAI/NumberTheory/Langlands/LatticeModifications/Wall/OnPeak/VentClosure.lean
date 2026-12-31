module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canonical
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.HeadwindClosure

/-!
# Laws of the concrete vent
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak

theorem ventLaw : VentLaw := by
  have := CC.headwind
  exact CC.ventLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnPeak
