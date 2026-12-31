module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Bud.SpringHarvest

/-! Spring closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar

public theorem springKit : SpringKit := by
  exact { green := fun w g m o f _ h => Bud.Sun.summer ⟨w,g,m,o,f⟩ h }

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
