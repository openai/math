module

public import OAI.NumberTheory.Langlands.LatticeModifications.MesaTail
import OAI.NumberTheory.Langlands.LatticeModifications.Walker
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.WidthClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure

/-! # Tail closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

public theorem tailLaw : TailLaw := by
  let := Emission.bareDepotLaw
  let := themeGrow
  let := haveService
  let := haveBoostLaw
  let := haveSpreadLaw
  refine { trip := fun ground hi hj le choir oath rows c z => ?_ }
  obtain ⟨_, h⟩ := SpreadLaw.takes c z ⟨choir, oath.backed (Oath.stand ground hj), rows⟩
  exact ⟨_,_,_,_,_,_,_, oath.walk ground c z hi hj le, h, rfl, mul_one _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP
