module

public import OAI.NumberTheory.Langlands.FieldMotionGroups

/-! Identification with absolute groups for the rational field. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  (ι : ClosureHom ℚ ℚ)

namespace KF

lemma rational_mem (k : K) : k ∈ KF K ι := by
  obtain ⟨σ, rfl⟩ := ClosureHom.exists_auto (.id ℚ) ι (Subsingleton.elim ..)
  rw [ClosureHom.id_comp, mem_KF]
  refine ⟨σ * GalCompact.gal K k * σ⁻¹, ?_⟩
  rw [ClosureHom.auto_galMap_apply]
  group

/-- Over the rationals the inclusion of compact groups is an isomorphism. -/
def rational : KF K ι ≃ₜ* K where
  toFun := Subtype.val
  invFun k := ⟨k, rational_mem K ι k⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

lemma rational_apply (k) : rational K ι k = k := rfl
@[simp] lemma coe_rational_symm (k) : ((rational K ι).symm k : K) = k := rfl

end KF

namespace ZF

/-- Over the rationals the inclusion of motion groups is an isomorphism. -/
def rational : ZF K ι ≃ₜ* TimeGroup K where
  toFun := subtype K ι
  invFun z := (z.1, (KF.rational K ι).symm z.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (subtype K ι).continuous
  continuous_invFun := continuous_fst.prodMk ((KF.rational K ι).symm.continuous.comp continuous_snd)

lemma rational_apply (z) : rational K ι z = subtype K ι z := rfl

@[simp] lemma subtype_rational_symm (z) :
    subtype K ι ((rational K ι).symm z) = z := rfl

@[simp] lemma rational_symm_fst (z) : ((rational K ι).symm z).1 = z.1 := rfl
@[simp] lemma rational_symm_snd (z) :
    ((rational K ι).symm z).2 = (KF.rational K ι).symm z.2 := rfl

lemma subtype_surjective : Function.Surjective (subtype K ι) :=
  (rational K ι).surjective

end ZF

end OAI.NumberTheory.Langlands
