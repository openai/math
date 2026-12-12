module

public import OAI.NumberTheory.Vojta.Unbounded.Four.EvaluationField
import OAI.NumberTheory.Vojta.Unbounded.RadicalExtension

/-! # Radical under extension -/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Four

lemma rad_anti {ι : Type} [Finite ι] {E F : Num} [NumberField E] [NumberField F]
    (hle : E ≤ F) {x : ι → K} (hmem : ∀ i, x i ∈ E) (hx : ∀ i, x i ≠ 0) :
    rad F x ≤ rad E x := by
  rw [rad_eq (fun i => hle (hmem i)), rad_eq hmem]
  apply radical_map_le (IntermediateField.inclusion hle).toRingHom
    (a := fun i => ⟨x i, hmem i⟩)
  intro i hi
  exact hx i (congrArg Subtype.val hi)

end OAI.NumberTheory.Vojta.Unbounded.Four
