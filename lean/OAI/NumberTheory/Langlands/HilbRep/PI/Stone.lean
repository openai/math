module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Stone–Weierstrass for the compact-open topology -/

noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open Topology

variable {X : Type*} [TopologicalSpace X]

private theorem dense_star (A : StarSubalgebra ℂ C(X,ℂ)) (h : A.SeparatesPoints) :
    Dense (A : Set C(X,ℂ)) := by
  intro f
  rw [mem_closure_iff]
  intro U ho hf
  have hf0 : (fun g => g + f) ⁻¹' U ∈ 𝓝 (0 : C(X,ℂ)) :=
    (ho.preimage (continuous_id.add continuous_const)).mem_nhds (by simpa)
  obtain ⟨⟨K,ε⟩,⟨hk,he⟩,hs⟩ :=
    (Metric.nhds_basis_ball (x := (0 : ℂ))).nhds_continuousMapConst.mem_iff.mp hf0
  have := isCompact_iff_compactSpace.mp hk
  let r := ContinuousMap.compStarAlgHom' ℂ ℂ (⟨_,continuous_subtype_val⟩ : C(K,X))
  let B := A.map r
  have hb : B.SeparatesPoints := by
    intro x y hne
    obtain ⟨_,⟨g,hg,rfl⟩,hne⟩ := h (Subtype.val_injective.ne hne)
    exact ⟨_,⟨r g,⟨g,hg,rfl⟩,rfl⟩,hne⟩
  have hd : r f ∈ closure (B : Set C(K,ℂ)) := by
    change _ ∈ B.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hb]
    trivial
  obtain ⟨_,⟨g,hg,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hd ε he
  rw [dist_comm, dist_eq_norm] at hd
  have : g - f + f ∈ U := hs (by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right]
    exact ((r g - r f).norm_coe_le_norm ⟨x,hx⟩).trans_lt hd)
  rw [sub_add_cancel] at this
  exact ⟨g,this,hg⟩

open scoped Pointwise in
public theorem dense_span (S : Set C(X,ℂ)) (hone : 1 ∈ S)
    (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    (hstar : ∀ f ∈ S, star f ∈ S)
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ S, f x ≠ f y) :
    Dense (Submodule.span ℂ S : Set C(X,ℂ)) := by
  let A := StarAlgebra.adjoin ℂ S
  have hd : Dense (A : Set C(X,ℂ)) := dense_star _ (by
    intro x y hne
    obtain ⟨f,hf,h⟩ := hsep x y hne
    exact ⟨_,⟨f,StarAlgebra.subset_adjoin ℂ S hf,rfl⟩,h⟩)
  suffices A.toSubalgebra.toSubmodule ≤ Submodule.span ℂ S from hd.mono this
  unfold A
  rw [StarAlgebra.adjoin_toSubalgebra, Algebra.adjoin_eq_span]
  let M : Submonoid C(X,ℂ) := ⟨⟨S,fun hf hg => hmul _ hf _ hg⟩,hone⟩
  have h : S ∪ star S ⊆ (M : Set C(X,ℂ)) := Set.union_subset le_rfl (by
    intro f hf
    change f ∈ S
    simpa using (hstar (star f) hf))
  exact Submodule.span_mono (Submonoid.closure_le.mpr h)

end OAI.NumberTheory.Langlands.HilbRep.PI
