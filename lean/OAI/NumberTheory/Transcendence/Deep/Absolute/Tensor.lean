module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Transport in tensor products

Operations on the scalar extension module `A ⊗[R] M`.

* Use `f.baseChange A` for transport along a linear map `f` on modules.
* Use `tensorCoeff σ` for (semilinear) transport along an R-algebra hom `σ`.
* Use `tensorPair A f` for the extension of a pairing `f` to scalar extensions.
-/

public section
noncomputable section

open TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

section Coeff
variable [Algebra R A] [Algebra R B] [Module R M] (σ : A →ₐ[R] B)

/-- Change the coefficient algebra on scalar extension. -/
def tensorCoeff (σ : A →ₐ[R] B) : A ⊗[R] M →ₗ[R] B ⊗[R] M :=
  σ.toLinearMap.rTensor M

lemma tensorCoeff_apply (x : A ⊗[R] M) :
    tensorCoeff σ x = σ.toLinearMap.rTensor M x := by rfl

@[simp] lemma tensorCoeff_tmul (a : A) (x : M) :
    tensorCoeff σ (a ⊗ₜ[R] x) = σ a ⊗ₜ[R] x := by rw [tensorCoeff_apply]; simp

lemma tensorCoeff_smul (a : A) (x : A ⊗[R] M) :
    tensorCoeff σ (a • x) = σ a • tensorCoeff σ x := by
  induction x <;> simp_all [smul_add, smul_tmul']

@[simp] lemma tensorCoeff_id (x : A ⊗[R] M) :
    tensorCoeff (AlgHom.id R A) x = x := by
  induction x <;> simp_all

lemma tensorCoeff_comp [Algebra R C] (τ : B →ₐ[R] C) (x : A ⊗[R] M) :
    tensorCoeff (τ.comp σ) x = tensorCoeff τ (tensorCoeff σ x) := by
  induction x <;> simp_all

lemma tensorCoeff_baseChange [Module R N] (f : M →ₗ[R] N) (x : A ⊗[R] M) :
    tensorCoeff σ (f.baseChange A x) = f.baseChange B (tensorCoeff σ x) := by
  induction x <;> simp_all

lemma isBC_tensorCoeff :
    IsBC σ.toRingHom (tensorCoeff (M := M) σ) := by
  let g : A ⊗[R] M →ₛₗ[σ.toRingHom] B ⊗[R] M :=
    { tensorCoeff σ with map_smul' := tensorCoeff_smul σ }
  refine (IsBC.tensor R A M).of_comp g ((IsBC.tensor R B M).congr (by ext; simp) fun m => ?_)
  change _ = tensorCoeff σ _
  simp

lemma tensorCoeff_injective [Module.Flat R M] (h : Function.Injective σ) :
    Function.Injective (tensorCoeff (M := M) σ) :=
  Module.Flat.rTensor_preserves_injective_linearMap σ.toLinearMap h

lemma tensorCoeff_surjective (h : Function.Surjective σ) :
    Function.Surjective (tensorCoeff (M := M) σ) :=
  (isBC_tensorCoeff σ).surjective h

lemma tensorCoeff_bijective (h : Function.Bijective σ) :
    Function.Bijective (tensorCoeff (M := M) σ) :=
  (isBC_tensorCoeff σ).bijective h

lemma repr_tensorCoeff {ι : Type*} (b : Module.Basis ι R M) (x : A ⊗[R] M) (i : ι) :
    (b.baseChange B).repr (tensorCoeff σ x) i = σ ((b.baseChange A).repr x i) := by
  induction x <;> simp_all [Module.Basis.baseChange_repr_tmul]

end Coeff

section Pair
variable [Algebra R A] [Module R M] [Module R N] [Module R P]
variable (A) (p : M →ₗ[R] N →ₗ[R] P)

/-- Pairing on scalar extension. -/
def tensorPair : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] A ⊗[R] P :=
  (LinearMap.baseChangeHom R A N P ∘ₗ p).liftBaseChange A

variable {A}

lemma tensorPair_tmul_left (a : A) (x : M) :
    tensorPair A p (a ⊗ₜ[R] x) = a • (p x).baseChange A :=
  (LinearMap.baseChangeHom R A N P ∘ₗ p).liftBaseChange_tmul A a x

@[simp]
lemma tensorPair_tmul (a b : A) (x : M) (y : N) :
    tensorPair A p (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) = (a * b) ⊗ₜ[R] p x y := by
  simp [tensorPair_tmul_left, smul_tmul']

lemma tensorPair_flip (x : A ⊗[R] M) (y : A ⊗[R] N) :
    tensorPair A p.flip y x = tensorPair A p x y := by
  induction y with
  | tmul => induction x <;> simp_all [mul_comm]
  | _ => simp_all

lemma tensorCoeff_tensorPair [Algebra R B] (σ : A →ₐ[R] B)
    (x : A ⊗[R] M) (y : A ⊗[R] N) :
    tensorCoeff σ (tensorPair A p x y) =
      tensorPair B p (tensorCoeff σ x) (tensorCoeff σ y) := by
  induction y with
  | tmul => induction x <;> simp_all
  | _ => simp_all

variable {M' N' P' : Type*} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  [Module R M'] [Module R N'] [Module R P']

lemma baseChange_tensorPair (p' : M' →ₗ[R] N' →ₗ[R] P')
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : P →ₗ[R] P')
    (e : ∀ m n, h (p m n) = p' (f m) (g n))
    (x : A ⊗[R] M) (y : A ⊗[R] N) :
    h.baseChange A (tensorPair A p x y) =
      tensorPair A p' (f.baseChange A x) (g.baseChange A y) := by
  induction y with
  | tmul => induction x <;> simp_all
  | _ => simp_all

end Pair

end OAI.NumberTheory.Transcendence.Deep
