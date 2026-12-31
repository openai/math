module

public import OAI.NumberTheory.Langlands.LatticeModifications.StepsUp

/-!
# §2.1: quotient line with its embedding

We use `B` with basis one as the normal line `N = z⁻¹R/R`, since
the equation `z` is given. That is, present `z⁻¹R` by numerators
(copy of `R`; inclusion of `R` given by multiplication by `z`,
injective); then the map taking `a/z` to `π a` is surjective
with kernel `R` by the leg hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {R B : Type} [CommRing R] [CommRing B]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {n r : ℕ} {L M : Submodule R V}

open TensorProduct
open scoped Pointwise

/-- The quotient `z⁻¹M/M`, identified with `(M/zM) ⊗ N`.
Sends `x` to `zx ⊗ 1`. -/
def normalMap (z : R) (π : R →+* B) (M : Submodule R V) :
    divide z M →ₛₗ[π] (Change π M ⊗[B] B) :=
  (TensorProduct.rid B _).symm.toLinearMap.comp ((toChange π M).comp
    (((LinearMap.lsmul R V z).comp (divide z M).subtype).codRestrict M (fun x ↦ x.2)))

lemma normalMap_apply (x : divide z M) :
    normalMap z π M x = toChange π M ⟨z • (x : V), x.2⟩ ⊗ₜ 1 := rfl

lemma normalMap_exact (H : Leg z π) (hz : Function.Bijective (fun x : V ↦ z • x)) :
    Function.Surjective (normalMap z π M) ∧
      ∀ x : divide z M, normalMap z π M x = 0 ↔ (x : V) ∈ M := by
  constructor
  · intro t
    obtain ⟨m, rfl⟩ := (TensorProduct.rid B _).symm.surjective t
    obtain ⟨⟨y,hy⟩, rfl⟩ := H.surj_change m
    obtain ⟨x, rfl⟩ := hz.2 y
    exact ⟨⟨x, hy⟩, rfl⟩
  · intro x
    change (TensorProduct.rid B _).symm (toChange π M ⟨z • (x : V), x.2⟩) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, H.change_eq_zero]
    refine ⟨?_, fun h ↦ ⟨⟨x,h⟩, rfl⟩⟩
    rintro ⟨y, hy⟩
    have : (y : V) = x := hz.1 (congrArg Subtype.val hy)
    rw [← this]
    exact y.2

/-- Quotient formula in its ambient module. The kernel here is the one giving
the inverse direction in `upward`. -/
lemma IsModification.normal (h : IsModification z π r L M)
    (H : Leg z π) (hz : Function.Injective (fun x : V ↦ z • x)) :
    ∃ e : StepQuot π L M ≃ₗ[B] (stepKernel π M (z • L) ⊗[B] B),
      ∀ x : L, ((stepKernel π M (z • L)).subtype.rTensor B)
        (e (stepQuot π L M x)) = normalMap z π M ⟨x, h.le_divide x.2⟩ := by
  refine ⟨(stepQuotUp H hz h.le_divide).trans (TensorProduct.rid B _).symm, fun x ↦ ?_⟩
  rw [LinearEquiv.trans_apply, rid_symm_apply, LinearMap.rTensor_tmul,
    Submodule.subtype_apply, stepQuotUp_apply]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications
