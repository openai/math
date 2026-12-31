module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceTensor

/-!
# Transporting the mint

Scalar enrichment goes forward along tensor functors, with
reflection: if G, F are tensor and F is linear, G is linear
whenever G ∘ F is linear. This lets us check linearity merely by
agreement on constants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Space
open scoped Ac

variable {C D E : Ac} [Space C]

section
variable [Space D] [Space E]

theorem Linear.congr {F F' : AF C D} (h : Linear F) (e : AI F F') : Linear F' := by
  intro a X
  apply (e.app X).hom_isIso.cancel_left.mp
  rw [← e.natural, h, nat]

theorem Linear.seq {F : AF C D} {G : AF D E} (hf : Linear F) (hg : Linear G) :
    Linear (F.seq G) := fun a X => (congrArg G.map (hf a X)).trans (hg a _)

theorem linear_id : Linear (AF.id C) := fun _ _ => rfl
end

variable [Tensor C] [Tensor D]

/-- Scalar lift. -/
@[instance_reducible]
def Space.along (F : TFun C D) : Space D :=
  .ofTensor (F.mapUnitHom.comp (scalar (tUnit C)))

theorem SpaceTensor.along (F : TFun C D) : letI := Space.along F; SpaceTensor D :=
  .ofTensor _

variable [SpaceTensor C]

theorem linear_along (F : TFun C D) : letI := Space.along F; Linear F.toAF := by
  let := Space.along F
  let := SpaceTensor.along F
  rw [linear_iff]
  exact fun a => (coeff_ofTensor_apply (F.mapUnitHom.comp (scalar (tUnit C))) a).symm

variable [Space D] [SpaceTensor D]

theorem linear_of_unit_test (F : TFun C D) {X : C} (i : IsoA (tUnit C) X)
    (h : ∀ a, F.map (scalar X a) = scalar (F X) a) : Linear F.toAF := by
  refine (linear_iff F).mpr fun a => ?_
  have h' : F.map (scalar (tUnit C) a) = scalar _ a := by
    apply (F.map_isIso i.hom_isIso).cancel_right.mp
    rw [← F.map_seq, nat, F.map_seq, h, nat]
  rw [TFun.mapUnit, h', nat, F.unit.hom_inv_seq]

variable [Tensor E] [Space E] [SpaceTensor E]

omit [SpaceTensor C] in
theorem Linear.of_seq (F : TFun C D) (G : TFun D E)
    (hf : Linear F.toAF) (h : Linear (F.toAF.seq G.toAF)) : Linear G.toAF :=
  linear_of_unit_test G F.unit fun a => by
    rw [← hf]
    exact h a _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
