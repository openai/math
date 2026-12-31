module

public import OAI.NumberTheory.Langlands.IsBC
public import Mathlib.LinearAlgebra.TensorProduct.Map
import OAI.NumberTheory.Langlands.IsBCTensor

/-!
# Tensor product commutes with base change
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open TensorProduct

variable {R S : Type} [CommRing R] [CommRing S]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {M' N' : Type} [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  {σ : R →+* S} {f : M →ₛₗ[σ] M'} {g : N →ₛₗ[σ] N'}

lemma IsBC.tensor (hf : IsBC f) (hg : IsBC g) : IsBC (TensorProduct.map f g) := by
  let := σ.toAlgebra
  let e : (S ⊗[R] (M ⊗[R] N)) ≃ₗ[S] (M' ⊗[S] N') :=
    AlgebraTensorModule.distribBaseChange R S M N ≪≫ₗ
      TensorProduct.congr (IsBC.fromTensor (f := f) hf) (IsBC.fromTensor (f := g) hg)
  have he : TensorProduct.map f g = e.toLinearMap.comp (extendSL R S _) := by
    refine TensorProduct.ext' fun x y => ?_
    simp [e, extendSL_apply]
  rw [he]
  exact (IsBC.equiv e).comp (isBC_extendSL ..)

end OAI.NumberTheory.Langlands
