module

public import OAI.Yamabe.Surgery.ExceptionalCap.Filling
public import OAI.Yamabe.Surgery.EulerCharacteristic.HomologicalFormula
import OAI.Yamabe.Surgery.EulerCharacteristic.SurgeryInvariance

/-! Apply torus-surgery invariance twice. -/

namespace OAI

namespace Yamabe.Surgery.EulerCharacteristic

open AlgebraicTopology.AugmentedSingular

lemma arc : HasEulerCharacteristic ℚ blockManifold 2 → HasEulerCharacteristic ℚ arcFilling 2 := by
  refine preserve ArcTorus.surgery_good ArcTorus.operation.isMarking
    (Homeomorph.prodProdProdComm ℝ UnitAddCircle ℝ UnitAddCircle) ArcTorus.radius ?_ ?_
  · intro z
    change (|z.1.1| < _ ∧ |z.2.1| < _) ↔ ‖(z.1.1, z.2.1)‖ < _
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  · intro z
    rw [Prod.ext_iff]
    rfl

open ExceptionalCap

variable (j : ℕ)

lemma cap : HasEulerCharacteristic ℚ arcFilling 2 → HasEulerCharacteristic ℚ (filledManifold j) 2 :=
  preserve (surgery_good j) (operation j).isMarking
    (Homeomorph.refl _) arcFillingChart.width (fun _ => Iff.rfl) (fun _ => Iff.rfl)

public theorem via_surgeries :
    HasEulerCharacteristic ℚ blockManifold 2 → HasEulerCharacteristic ℚ (filledManifold j) 2 :=
  fun h => cap j (arc h)

end Yamabe.Surgery.EulerCharacteristic

end OAI
