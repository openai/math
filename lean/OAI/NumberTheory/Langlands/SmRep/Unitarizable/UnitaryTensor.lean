module

public import OAI.NumberTheory.Langlands.SmRep.UnitaryBasic
import OAI.NumberTheory.Langlands.SmRep.Tensor
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tensoring unitarizable representations
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

variable {π σ : SmRep G} {τ : SmRep H}

lemma Unitarizable.tensor (hp : π.Unitarizable) (hs : σ.Unitarizable) :
    (π.tensor σ).Unitarizable := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨d,hd⟩ := hs
  let : NormedAddCommGroup π := c.toNormedAddCommGroup
  let : NormedAddCommGroup σ := d.toNormedAddCommGroup
  let : InnerProductSpace ℂ π := .ofCore c.toCore
  let : InnerProductSpace ℂ σ := .ofCore d.toCore
  refine ⟨InnerProductSpace.toCore (E := π ⊗[ℂ] σ), ?_⟩
  intro g x y
  let b (x y : π ⊗[ℂ] σ) := inner ℂ x y
  change b _ _ = b _ _
  unfold b
  induction x using TensorProduct.inductionOn with
  | add _ _ h k => rw [map_add, inner_add_left, inner_add_left, h, k]
  | tmul _ _ =>
    induction y using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add, inner_add_right, inner_add_right, h, k]
    | tmul _ _ =>
      rw [tensor_ρ_tmul, tensor_ρ_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul]
      exact congrArg₂ _ (hc g _ _) (hd g _ _)

lemma Unitarizable.outer (hp : π.Unitarizable) (ht : τ.Unitarizable) :
    (π.outer τ).Unitarizable :=
  (hp.pull _).tensor (ht.pull _)

lemma Unitarizable.of_outer_left (h : (π.outer τ).Unitarizable) (hn : Nontrivial τ) :
    π.Unitarizable :=
  let ⟨_,hy⟩ := exists_ne (0 : τ)
  (h.pull _).of_injective _ (π.outerInl_injective τ hy)

lemma Unitarizable.of_outer_right (h : (π.outer τ).Unitarizable) (hn : Nontrivial π) :
    τ.Unitarizable :=
  let ⟨_,hx⟩ := exists_ne (0 : π)
  (h.pull _).of_injective _ (π.outerInr_injective τ hx)

end OAI.NumberTheory.Langlands.SmRep
