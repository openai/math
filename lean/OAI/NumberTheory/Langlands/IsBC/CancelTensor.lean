module

public import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Tensoring one factor across a base change

If the other factor already has the extended scalars, this doesn't change the
tensor product. We only state existence of an additive equivalence, to keep
the statement independent of scalar tower instances.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open TensorProduct TensorProduct.AlgebraTensorModule

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
  {N P : Type} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module S P]
  {f : N →ₛₗ[σ] P}

lemma IsBC.cancelTensor (hf : IsBC f) (M : Type*) [AddCommGroup M]
    [Module R M] [Module S M] (h : ∀ (r : R) (m : M), σ r • m = r • m) :
    ∃ e : M ⊗[R] N ≃+ M ⊗[S] P, ∀ (m : M) (n : N), e (m ⊗ₜ n) = m ⊗ₜ f n := by
  let := σ.toAlgebra
  have : IsScalarTower R S M := .of_algebraMap_smul h
  let g : N →ₛₗ[algebraMap R S] P := f
  have hg : IsBC g := hf
  refine ⟨((cancelBaseChange R S S M N).symm.trans
    (TensorProduct.congr (LinearEquiv.refl _ _) hg.fromTensor)).toAddEquiv, ?_⟩
  intro m n
  change TensorProduct.congr (LinearEquiv.refl S M) hg.fromTensor
    ((cancelBaseChange R S S M N).symm (m ⊗ₜ n)) =
    m ⊗ₜ g n
  rw [cancelBaseChange_symm_tmul, TensorProduct.congr_tmul, IsBC.fromTensor_tmul, one_smul]
  rfl

end OAI.NumberTheory.Langlands
