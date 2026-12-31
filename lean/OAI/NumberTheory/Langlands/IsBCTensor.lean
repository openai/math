module

public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Comparison with tensoring up
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open TensorProduct

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

section

variable [Module R N] [IsScalarTower R S N]

variable (S) in
/-- A map into restriction of scalars considered as a semilinear map. -/
def toSL (f : M →ₗ[R] N) : M →ₛₗ[algebraMap R S] N :=
  { f with
    map_smul' := fun r x ↦ (f.map_smul _ _).trans (algebraMap_smul S r (f x)).symm }

/-- A semilinear map considered as linear into restriction of scalars. -/
def ofSL (f : M →ₛₗ[algebraMap R S] N) : M →ₗ[R] N :=
  { f with
    map_smul' := fun r x ↦ (f.map_smulₛₗ _ _).trans (algebraMap_smul S r (f x)) }

@[simp] lemma toSL_apply (f : M →ₗ[R] N) (m : M) : toSL S f m = f m := rfl

@[simp] lemma ofSL_apply (f : M →ₛₗ[algebraMap R S] N) (m : M) : ofSL f m = f m := rfl

lemma isBC_toSL_iff {f : M →ₗ[R] N} : IsBC (toSL S f) ↔ IsBaseChange S f := by
  rw [IsBaseChange.iff_lift_unique]
  constructor
  · intro h P _ _ _ _ k
    let : AddCommGroup P := Module.addCommMonoidToAddCommGroup R
    obtain ⟨k', hk, hu⟩ := h (toSL S k)
    exact ⟨k', LinearMap.ext hk, fun u e ↦ hu u (DFunLike.congr_fun e)⟩
  · intro h P _ _ k
    let := Module.restrictScalars R S P
    have := IsScalarTower.restrictScalars R S P
    obtain ⟨k', hk, hu⟩ := h P (ofSL k)
    exact ⟨k', DFunLike.congr_fun hk, fun u e ↦ hu u (LinearMap.ext e)⟩

lemma isBC_iff {f : M →ₛₗ[algebraMap R S] N} : IsBC f ↔ IsBaseChange S (ofSL f) :=
  isBC_toSL_iff (f := ofSL f)

end

variable (R S M) in
/-- Tautological semilinear map to the scalar extension. -/
noncomputable def extendSL : M →ₛₗ[algebraMap R S] (S ⊗[R] M) :=
  toSL S (TensorProduct.mk R S M 1)

lemma extendSL_apply (m : M) : extendSL R S M m = 1 ⊗ₜ m := rfl

variable (R S M) in
lemma isBC_extendSL : IsBC (extendSL R S M) :=
  isBC_toSL_iff.mpr (TensorProduct.isBaseChange ..)

variable {f : M →ₛₗ[algebraMap R S] N}

/-- Identify a base change with a scalar extension. -/
noncomputable def IsBC.fromTensor (hf : IsBC f) : (S ⊗[R] M) ≃ₗ[S] N :=
  (isBC_extendSL ..).compare hf

@[simp]
lemma IsBC.fromTensor_tmul (hf : IsBC f) (s : S) (m : M) :
    hf.fromTensor (s ⊗ₜ m) = s • f m := by
  have : hf.fromTensor ((1 : S) ⊗ₜ m) = f m := (isBC_extendSL ..).compare_apply hf m
  simpa [smul_tmul'] using (hf.fromTensor.map_smul s ((1 : S) ⊗ₜ m)).trans
    (congrArg (s • ·) this)

omit [Algebra R S] in
lemma IsBC.ringHom (σ : R →+* S) : IsBC σ.toSemilinearMap := by
  let := σ.toAlgebra
  exact isBC_toSL_iff.mpr (IsBaseChange.linearMap R S)

end OAI.NumberTheory.Langlands
