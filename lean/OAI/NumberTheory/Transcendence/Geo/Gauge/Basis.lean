module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Coordinates over an extension

Additions to linear algebra for passing from vector spaces to matrix systems.

* `LinearMap.toMatrixOver σ b c f`: matrix, entries via σ.
* `LinearEquiv.toGL b c e`: as a unit.
* `LinearMap.baseChange₂ S μ`: scalar extension of a bilinear operation.

The matrix we use for a bilinear map `μ : M →ₗ[R] N →ₗ[R] P` is
`LinearMap.toMatrix (b.tensorProduct c) d (TensorProduct.lift μ)`.
-/

@[expose] public section
noncomputable section

open Function Matrix Module
open scoped TensorProduct Kronecker

variable {i : Type*} [DecidableEq i] [Fintype i]
variable {j : Type*} [DecidableEq j] [Fintype j]
variable {k : Type*} [DecidableEq k] [Fintype k]
variable {l : Type*} [DecidableEq l] [Fintype l]

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable {Q : Type*} [AddCommGroup Q] [Module R Q]

namespace LinearMap

variable (σ : R →+* S) (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (e : Basis l R Q)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)

/-- Matrix, sending coefficients through `σ`. -/
def toMatrixOver : Matrix j i S := (toMatrix b c f).map σ

omit [DecidableEq j] in
lemma toMatrixOver_apply (y : j) (x : i) :
    toMatrixOver σ b c f y x = σ (c.repr (f (b x)) y) := by
  rw [toMatrixOver, Matrix.map_apply, toMatrix_apply]

@[simp] lemma toMatrixOver_id :
    toMatrixOver σ b b LinearMap.id = 1 := by
  rw [toMatrixOver, toMatrix_id]
  exact Matrix.map_one _ (map_zero σ) (map_one σ)

omit [DecidableEq k] in
lemma toMatrixOver_comp :
    toMatrixOver σ b d (g ∘ₗ f) = toMatrixOver σ c d g * toMatrixOver σ b c f := by
  unfold toMatrixOver
  rw [toMatrix_comp b c d, Matrix.map_mul]

omit [DecidableEq j] in
lemma toMatrix_bc [Algebra R S] :
    toMatrix (b.baseChange S) (c.baseChange S) (f.baseChange S) =
      toMatrixOver (algebraMap R S) b c f := by
  ext y x
  rw [toMatrix_apply, Basis.baseChange_apply, baseChange_tmul,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, toMatrixOver_apply]


omit [DecidableEq l] in
lemma toMatrix_square_iff (f₁ : M →ₗ[R] N) (f₂ : N →ₗ[R] Q)
    (g₁ : M →ₗ[R] P) (g₂ : P →ₗ[R] Q) :
    toMatrix c e f₂ * toMatrix b c f₁ = toMatrix d e g₂ * toMatrix b d g₁ ↔
      ∀ x, f₂ (f₁ x) = g₂ (g₁ x) := by
  rw [← toMatrix_comp, ← toMatrix_comp, (toMatrix b e).injective.eq_iff]
  exact DFunLike.ext_iff

omit [DecidableEq j] in
lemma toMatrix_mulVec_equivFun (x : M) :
    toMatrix b c f *ᵥ b.equivFun x = c.equivFun (f x) :=
  toMatrix_mulVec_repr b c f x

omit [DecidableEq j] in
lemma toMatrix_equivFun_comp :
    (toMatrix b c f).mulVecLin ∘ₗ b.equivFun = c.equivFun.toLinearMap ∘ₗ f :=
  DFunLike.ext _ _ (toMatrix_mulVec_equivFun b c f)

omit [DecidableEq k] in
lemma exact_toMatrix_mulVec :
    Exact (toMatrix b c f).mulVec (toMatrix c d g).mulVec ↔ Exact f g :=
  Exact.iff_of_ladder_linearEquiv
    (toMatrix_equivFun_comp b c f) (toMatrix_equivFun_comp c d g)

omit [DecidableEq j] in
private lemma toMatrix_comp_equivFun :
    (toMatrix b c f).mulVec ∘ b.equivFun.toEquiv = c.equivFun.toEquiv ∘ f :=
  funext (toMatrix_mulVec_equivFun b c f)


omit [DecidableEq j] in
lemma injective_toMatrix_mulVec : Injective (toMatrix b c f).mulVec ↔ Injective f := by
  rw [← b.equivFun.toEquiv.injective_comp, toMatrix_comp_equivFun, Equiv.comp_injective]

omit [DecidableEq j] in
lemma surjective_toMatrix_mulVec : Surjective (toMatrix b c f).mulVec ↔ Surjective f := by
  rw [← b.equivFun.toEquiv.surjective_comp, toMatrix_comp_equivFun, Equiv.comp_surjective]

end LinearMap

namespace LinearEquiv
open LinearMap
variable (b : Basis i R M) (c : Basis i R N) (d : Basis i R P)
  (e : M ≃ₗ[R] N) (e' : N ≃ₗ[R] P)

/-- Coordinates as an invertible matrix. -/
def toGL : GL i R where
  val := toMatrix b c e.toLinearMap
  inv := toMatrix c b e.symm.toLinearMap
  val_inv := by rw [← toMatrix_comp]; simp [toMatrix_id]
  inv_val := by rw [← toMatrix_comp]; simp [toMatrix_id]

lemma val_toGL : (toGL b c e).val = toMatrix b c e.toLinearMap := rfl

@[simp] lemma toGL_refl : toGL b b (LinearEquiv.refl R M) = 1 :=
  Units.ext (toMatrix_id b)

@[simp] lemma toGL_symm : toGL c b e.symm = (toGL b c e)⁻¹ :=
  Units.ext rfl

lemma toGL_trans : toGL b d (e.trans e') = toGL c d e' * toGL b c e :=
  Units.ext (toMatrix_comp b c d e'.toLinearMap e.toLinearMap)

/-- From invertible matrix to isomorphism of modules. -/
def ofGL (u : GL i R) : M ≃ₗ[R] N :=
  .ofLinearMap (Matrix.toLin b c u.val) (Matrix.toLin c b u.inv)
    (by rw [← Matrix.toLin_mul, u.val_inv, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, u.inv_val, Matrix.toLin_one])

@[simp] lemma toGL_ofGL (u : GL i R) : toGL b c (ofGL b c u) = u :=
  Units.ext (toMatrix_toLin b c u.val)

@[simp] lemma ofGL_toGL : ofGL b c (toGL b c e) = e :=
  LinearEquiv.toLinearMap_injective (Matrix.toLin_toMatrix b c e.toLinearMap)

end LinearEquiv


variable (S) [Algebra R S]

namespace TensorProduct

variable (R M N)

/-- Scalar extension is monoidal. -/
def baseChangeTensor :
    ((S ⊗[R] M) ⊗[S] (S ⊗[R] N)) ≃ₗ[S] S ⊗[R] (M ⊗[R] N) :=
  AlgebraTensorModule.tensorTensorTensorComm R R S S S M S N ≪≫ₗ
    AlgebraTensorModule.congr (TensorProduct.lid S S) (.refl R _)

variable {S M N}

@[simp] lemma baseChangeTensor_tmul (s t : S) (m : M) (n : N) :
    baseChangeTensor R S M N ((s ⊗ₜ[R] m) ⊗ₜ[S] (t ⊗ₜ[R] n)) =
      (s * t) ⊗ₜ[R] (m ⊗ₜ[R] n) :=
  rfl

end TensorProduct


namespace LinearMap

variable (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (μ : M →ₗ[R] N →ₗ[R] P)

/-- Scalar extension of any bilinear operation. -/
def baseChange₂ :
    (S ⊗[R] M) →ₗ[S] (S ⊗[R] N) →ₗ[S] (S ⊗[R] P) :=
  TensorProduct.curry
    ((TensorProduct.lift μ).baseChange S ∘ₗ TensorProduct.baseChangeTensor R S M N)

@[simp] lemma baseChange₂_tmul (s t : S) (m : M) (n : N) :
    baseChange₂ S μ (s ⊗ₜ[R] m) (t ⊗ₜ[R] n) = (s * t) ⊗ₜ[R] μ m n :=
  rfl

lemma lift_baseChange₂ :
    TensorProduct.lift (baseChange₂ S μ) =
      (TensorProduct.lift μ).baseChange S ∘ₗ TensorProduct.baseChangeTensor R S M N :=
  TensorProduct.ext (LinearMap.ext fun _ => LinearMap.ext fun _ => rfl)

omit [DecidableEq k] in
lemma toMatrix_lift_bc :
    toMatrix ((b.baseChange S).tensorProduct (c.baseChange S)) (d.baseChange S)
        (TensorProduct.lift (baseChange₂ S μ)) =
      toMatrixOver (algebraMap R S) (b.tensorProduct c) d (TensorProduct.lift μ) := by
  ext z ⟨x, y⟩
  rw [toMatrix_apply, Basis.tensorProduct_apply, TensorProduct.lift.tmul,
    Basis.baseChange_apply, Basis.baseChange_apply, baseChange₂_tmul, mul_one,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, toMatrixOver_apply,
    Basis.tensorProduct_apply, TensorProduct.lift.tmul]


variable {M' : Type*} [AddCommGroup M'] [Module R M']
variable {N' : Type*} [AddCommGroup N'] [Module R N']
variable {P' : Type*} [AddCommGroup P'] [Module R P']
variable {i' : Type*} [DecidableEq i'] [Fintype i']
variable {j' : Type*} [DecidableEq j'] [Fintype j']
variable {k' : Type*} [DecidableEq k'] [Fintype k']

omit [DecidableEq k'] in
lemma toMatrix_bilinear_square_iff
    (b' : Basis i' R M') (c' : Basis j' R N') (d' : Basis k' R P')
    (μ' : M' →ₗ[R] N' →ₗ[R] P')
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : P →ₗ[R] P') :
    toMatrix d d' h * toMatrix (b.tensorProduct c) d (TensorProduct.lift μ) =
      toMatrix (b'.tensorProduct c') d' (TensorProduct.lift μ') *
        (toMatrix b b' f ⊗ₖ toMatrix c c' g) ↔
    ∀ x y, h (μ x y) = μ' (f x) (g y) := by
  have hm : toMatrix b b' f ⊗ₖ toMatrix c c' g =
      toMatrix (b.tensorProduct c) (b'.tensorProduct c') (TensorProduct.map f g) :=
    (TensorProduct.toMatrix_map ..).symm
  rw [hm, toMatrix_square_iff]
  constructor
  · intro hf x y
    simpa only [TensorProduct.map_tmul, TensorProduct.lift.tmul] using hf (x ⊗ₜ y)
  · intro hf z
    induction z with
    | tmul => rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hf]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end LinearMap
end Ring


namespace LinearMap

variable {R S : Type*} [Field R] [Field S]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {N : Type*} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]
variable (σ : R →+* S) (b : Basis i R M) (c : Basis j R N) (d : Basis k R P)
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)

omit [DecidableEq k] in
lemma exact_toMatrixOver_mulVec :
    Exact (toMatrixOver σ b c f).mulVec (toMatrixOver σ c d g).mulVec ↔ Exact f g := by
  let := σ.toAlgebra
  change Exact (toMatrixOver (algebraMap R S) b c f).mulVec
    (toMatrixOver (algebraMap R S) c d g).mulVec ↔ _
  rw [← toMatrix_bc, ← toMatrix_bc, exact_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact ..


omit [DecidableEq j] in
lemma injective_toMatrixOver_mulVec :
    Injective (toMatrixOver σ b c f).mulVec ↔ Injective f := by
  let := σ.toAlgebra
  change Injective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc, injective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective ..

omit [DecidableEq j] in
lemma surjective_toMatrixOver_mulVec :
    Surjective (toMatrixOver σ b c f).mulVec ↔ Surjective f := by
  let := σ.toAlgebra
  change Surjective (toMatrixOver (algebraMap R S) b c f).mulVec ↔ _
  rw [← toMatrix_bc, surjective_toMatrix_mulVec]
  exact Module.FaithfullyFlat.lTensor_surjective_iff_surjective ..

omit [DecidableEq j] in
lemma bijective_toMatrixOver_mulVec :
    Bijective (toMatrixOver σ b c f).mulVec ↔ Bijective f :=
  and_congr (injective_toMatrixOver_mulVec ..) (surjective_toMatrixOver_mulVec ..)

end LinearMap
