module

public import OAI.NumberTheory.Langlands.IsBC.AlgebraBasic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! # Base change of bases -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module

variable {ι R S : Type} [CommRing R] [CommRing S]
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {σ : R →+* S} {f : M →ₛₗ[σ] N}

lemma IsBC.of_basis (b : Basis ι R M) (c : Basis ι S N)
    (h : ∀ i, f (b i) = c i) : IsBC f := by
  intro P _ _ g
  let t := c.constr S (g ∘ b)
  have ht (i) : t (c i) = g (b i) := c.constr_basis S (g ∘ b) i
  have e : t.comp f = g := b.ext fun i => by rw [LinearMap.comp_apply, h, ht]
  exact ⟨t, DFunLike.congr_fun e, fun _ h' => c.ext fun i => by rw [ht, ← h]; exact h' _⟩

/-- Apply a ring map to coefficients. -/
def finsuppOver (ι : Type) (σ : R →+* S) : (ι →₀ R) →ₛₗ[σ] ι →₀ S where
  toFun := Finsupp.mapRange σ σ.map_zero
  map_add' x y := Finsupp.ext fun i => map_add σ (x i) (y i)
  map_smul' r x := Finsupp.ext fun i => map_mul σ r (x i)

@[simp] lemma finsuppOver_apply (x : ι →₀ R) (i) :
    finsuppOver ι σ x i = σ (x i) := rfl

@[simp] lemma finsuppOver_single (i : ι) (r : R) :
    finsuppOver ι σ (Finsupp.single i r) = Finsupp.single i (σ r) :=
  Finsupp.mapRange_single (hf := σ.map_zero)

lemma isBC_finsuppOver : IsBC (finsuppOver ι σ) :=
  IsBC.of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (by simp)

lemma IsBC.repr (b : Basis ι R M) :
    IsBC ((finsuppOver ι σ).comp b.repr.toLinearMap) :=
  isBC_finsuppOver.comp (IsBC.equiv _)

/-- Transport a basis along base change. -/
def IsBC.basis (hf : IsBC f) (b : Basis ι R M) : Basis ι S N :=
  Basis.ofRepr (hf.compare (IsBC.repr b))

lemma IsBC.basis_repr (hf : IsBC f) (b : Basis ι R M) (x : M) :
    (hf.basis b).repr (f x) = finsuppOver ι σ (b.repr x) :=
  hf.compare_apply (IsBC.repr b) x

@[simp] lemma IsBC.basis_apply (hf : IsBC f) (b : Basis ι R M) (i : ι) :
    hf.basis b i = f (b i) :=
  (hf.basis b).repr.injective (by rw [hf.basis_repr]; simp)

end OAI.NumberTheory.Langlands
