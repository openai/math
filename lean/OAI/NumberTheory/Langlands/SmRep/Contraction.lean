module

public import OAI.NumberTheory.Langlands.SmRep.Tensor

/-!
# Detecting tensors by contractions
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]

lemma contract_comm (l : V →ₗ[ℂ] ℂ) (m : W →ₗ[ℂ] ℂ) (t : V ⊗[ℂ] W) :
    m (contractLeft W l t) = l (contractRight V m t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add a b ha hb => simp [ha,hb]

lemma contractLeft_ext {s t : V ⊗[ℂ] W}
    (h : ∀ l, contractLeft W l s = contractLeft W l t) : s = t := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisLeft (Module.Free.chooseBasis ℂ V)).injective
  apply Finsupp.ext
  intro i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h _

lemma contractRight_ext {s t : V ⊗[ℂ] W}
    (h : ∀ m, contractRight V m s = contractRight V m t) : s = t := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisRight (Module.Free.chooseBasis ℂ W)).injective
  apply Finsupp.ext
  intro i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  exact h _

lemma tensor_ext_of_pairings {ι κ : Sort*} (l : ι → V →ₗ[ℂ] ℂ) (m : κ → W →ₗ[ℂ] ℂ)
    (hl : ∀ x y, (∀ i, l i x = l i y) → x = y)
    (hm : ∀ x y, (∀ j, m j x = m j y) → x = y)
    {s t : V ⊗[ℂ] W}
    (h : ∀ i j, m j (contractLeft W (l i) s) = m j (contractLeft W (l i) t)) :
    s = t := by
  apply contractRight_ext
  intro f
  apply hl
  intro i
  rw [← contract_comm, ← contract_comm]
  exact congrArg f (hm _ _ (h i))

lemma tensor_depends_finite {D : Type*} [AddCommGroup D] [Module ℂ D] (t : V ⊗[ℂ] W) :
    ∃ S : Set (V × W), S.Finite ∧
      ∀ f g : V ⊗[ℂ] W →ₗ[ℂ] D, (∀ p ∈ S, f (p.1 ⊗ₜ[ℂ] p.2) = g (p.1 ⊗ₜ[ℂ] p.2)) →
        f t = g t := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact ⟨_,Set.finite_singleton (x,y),fun _ _ h => h _ rfl⟩
  | add a b ha hb =>
    obtain ⟨S,hS,h⟩ := ha
    obtain ⟨T,hT,h'⟩ := hb
    refine ⟨_,hS.union hT, fun f g e => ?_⟩
    rw [map_add,map_add,h f g (fun p hp => e p (.inl hp)),h' f g (fun p hp => e p (.inr hp))]

end OAI.NumberTheory.Langlands.SmRep
