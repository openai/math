module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Tensor

/-! Simultaneous change of scalars and coefficients. -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
  [Algebra S B] [Algebra R B] [IsScalarTower R S B]
  {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

variable (S) (σ : A →ₐ[R] B)

/-- Extend both the coefficients and the module. -/
def tensorUp : A ⊗[R] M →ₗ[R] B ⊗[S] (S ⊗[R] M) :=
  ((AlgebraTensorModule.cancelBaseChange R S B B M).symm.toLinearMap.restrictScalars R) ∘ₗ tensorCoeff σ


lemma tensorUp_apply (x : A ⊗[R] M) :
    tensorUp S σ x =
      (AlgebraTensorModule.cancelBaseChange R S B B M).symm (tensorCoeff σ x) := by rfl

@[simp] lemma tensorUp_tmul (a : A) (m : M) :
    tensorUp S σ (a ⊗ₜ[R] m) = σ a ⊗ₜ[S] (1 ⊗ₜ[R] m) := by
  simp [tensorUp_apply]

lemma tensorUp_smul (a : A) (x : A ⊗[R] M) :
    tensorUp S σ (a • x) = σ a • tensorUp S σ x := by
  rw [tensorUp_apply, tensorCoeff_smul, map_smul, tensorUp_apply]

lemma tensorUp_baseChange (f : M →ₗ[R] N) (x : A ⊗[R] M) :
    tensorUp S σ (f.baseChange A x) =
      (f.baseChange S).baseChange B (tensorUp S σ x) := by
  induction x <;> simp_all

lemma tensorUp_tensorPair (p : M →ₗ[R] N →ₗ[R] P) (x : A ⊗[R] M) (y : A ⊗[R] N) :
    tensorUp S σ (tensorPair A p x y) =
      tensorPair B (tensorPair S p) (tensorUp S σ x) (tensorUp S σ y) := by
  induction y with
  | tmul => induction x <;> simp_all
  | _ => simp_all

lemma isBC_tensorUp :
    IsBC σ.toRingHom (tensorUp S (M := M) σ) :=
  by exact (IsBC.of_linearEquiv
    (AlgebraTensorModule.cancelBaseChange R S B B M).symm).comp (isBC_tensorCoeff σ)


variable {A' B' : Type*} [CommRing A'] [Algebra R A']
  [CommRing B'] [Algebra S B'] [Algebra R B'] [IsScalarTower R S B']

lemma tensorUp_tensorCoeff (σ' : A' →ₐ[R] B')
    (τ : A →ₐ[R] A') (τ' : B →ₐ[S] B')
    (e : ∀ a, σ' (τ a) = τ' (σ a))
    (x : A ⊗[R] M) :
    tensorUp S σ' (tensorCoeff τ x) =
      tensorCoeff τ' (tensorUp S σ x) := by
  induction x <;> simp_all

end OAI.NumberTheory.Transcendence.Deep
