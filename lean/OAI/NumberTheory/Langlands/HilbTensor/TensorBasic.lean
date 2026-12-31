module

public import OAI.NumberTheory.Langlands.HilbRepTensor
import Mathlib.Analysis.InnerProductSpace.Subspace
import OAI.Analysis.Langlands.TotalSets
import OAI.NumberTheory.Langlands.HilbTensor.TensorRealization

/-!
# Completed Hilbert tensor products

Starting with a realization of the product Gram kernel, take closed span for density.
Multilinearity follows by taking inner products.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbTensor

open Analysis.Langlands

open scoped InnerProductSpace

variable {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)]

section

variable [inst : Fintype ι] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private lemma norm_of_gram (x : ∀ i, E i) (v : V)
    (hv : ⟪v, v⟫_ℂ = ∏ i, ⟪x i, x i⟫_ℂ) :
    ‖v‖ = ∏ i, ‖x i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).mp
  simp only [inner_self_eq_norm_sq_to_K, Finset.prod_pow] at hv
  exact_mod_cast hv

private lemma good_of_gram [CompleteSpace V] (f : (∀ i, E i) → V)
    (hd : Dense (Submodule.span ℂ (Set.range f) : Set V))
    (hg : ∀ x y, ⟪f x, f y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ) :
    ∃ T : Model E, T.Good := by
  let c (x : ∀ i, E i) :=
    (MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap fun i => (innerSL ℂ (x i)).toLinearMap
  let m : MultilinearMap ℂ E V :=
    { toFun := f
      map_update_add' := by
        intro _ y i u v
        refine ext_inner_of_total_left f hd (fun x => ?_)
        rw [inner_add_right, hg, hg, hg]
        exact (c x).map_update_add y i u v
      map_update_smul' := by
        intro _ y i a u
        refine ext_inner_of_total_left f hd (fun x => ?_)
        rw [inner_smul_right, hg, hg]
        exact (c x).map_update_smul y i a u }
  have hm (x) : ‖m x‖ ≤ 1 * ∏ i, ‖x i‖ := by
    rw [one_mul]; exact (norm_of_gram x _ (hg x x)).le
  refine ⟨{ V := V, pure := m.mkContinuous 1 hm }, hd, ?_⟩
  intro fin
  obtain rfl : fin = inst := Subsingleton.elim ..
  exact hg

end

variable (E)

lemma good_chosen [Finite ι] : (chosen E).Good := by
  let := Fintype.ofFinite ι
  obtain ⟨V, _, _, _, a, _, _, _, _, _, _, ha, -⟩ :=
    exists_realization (fun i => .id ℂ (E i)) Finset.univ
  let S := Submodule.span ℂ (Set.range a)
  let f (x) : S.topologicalClosure := ⟨a x,
    S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self x))⟩
  apply chosen_good
  refine good_of_gram f ?_ ?_
  · refine total_in_submodule f ?_
    exact le_refl S.topologicalClosure
  · exact ha

lemma dense_pure [Finite ι] :
    Dense (Submodule.span ℂ (Set.range (pure E)) : Set (HilbTensor E)) :=
  (good_chosen E).1

lemma inner_pure [Fintype ι] (x y : ∀ i, E i) :
    ⟪pure E x, pure E y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ :=
  (good_chosen E).2 x y

lemma norm_pure [Fintype ι] (x : ∀ i, E i) :
    ‖pure E x‖ = ∏ i, ‖x i‖ :=
  norm_of_gram x _ (inner_pure E x x)

lemma ext_clm [Finite ι] {V : Type*} [TopologicalSpace V]
    [AddCommMonoid V] [Module ℂ V] [T2Space V]
    {f g : HilbTensor E →L[ℂ] V} (h : ∀ x, f (pure E x) = g (pure E x)) :
    f = g :=
  ContinuousLinearMap.ext_on (dense_pure E) (by rintro _ ⟨x, rfl⟩; exact h x)

lemma ext_inner [Finite ι] {x y : HilbTensor E}
    (h : ∀ z, ⟪x, pure E z⟫_ℂ = ⟪y, pure E z⟫_ℂ) : x = y :=
  ext_inner_of_total _ (dense_pure E) h

end OAI.NumberTheory.Langlands.HilbTensor
