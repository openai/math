module

public import OAI.NumberTheory.Langlands.ScalarRestrict

/-!
# Dimensions and subspaces on restricting scalars
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ResScalar

variable (k l V : Type*) [Field k] [Field l] [Algebra k l]
    [AddCommGroup V] [Module l V]

lemma finiteDimensional_iff [FiniteDimensional k l] :
    FiniteDimensional k (ResScalar k l V) ↔ FiniteDimensional l V := by
  constructor
  · intro h
    let := moduleOrig k l V
    exact Module.Finite.of_restrictScalars_finite k l (ResScalar k l V)
  · intro; infer_instance

lemma finrank :
    Module.finrank k (ResScalar k l V) = Module.finrank k l * Module.finrank l V := by
  let := moduleOrig k l V
  exact (Module.finrank_mul_finrank k l (ResScalar k l V)).symm

variable {k l V} {W : Type*} [AddCommGroup W] [Module k W]

set_option backward.isDefEq.respectTransparency.types false in
/-- If `s` corresponds to `t` under a scalar restriction isomorphism,
the induced scalar restriction isomorphism on these spaces. -/
def restrictEquivSubmodule (e : W ≃ₗ[k] ResScalar k l V)
    {s : Submodule k W} {t : Submodule l V}
    (h : ∀ x, x ∈ s ↔ addEquiv k l V (e x) ∈ t) :
    s ≃ₗ[k] ResScalar k l t where
  toFun x := (⟨e x, (h x).mp x.property⟩ : t)
  invFun (y : t) := ⟨e.symm y.val, (h _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv (y : t) := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' a x := Subtype.ext (map_smul e a x.val)

lemma restrictEquivSubmodule_apply (e : W ≃ₗ[k] ResScalar k l V)
    {s : Submodule k W} {t : Submodule l V}
    (h : ∀ x, x ∈ s ↔ addEquiv k l V (e x) ∈ t) (x : s) :
    (addEquiv k l t (restrictEquivSubmodule e h x)).val = addEquiv k l V (e x) := rfl

end OAI.NumberTheory.Langlands.ResScalar
