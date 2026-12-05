module

public import OAI.Yamabe.Cohomology.TraceCharts
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Sets.Opens

namespace OAI

/-!
# Restricting charts
-/

public section

namespace Yamabe.Cohomology.AlexanderSpanier

open Set Filter Topology TopologicalSpace
variable {X : Type*} [TopologicalSpace X] {x : X} {s : Set X}

lemma LocalChart.shrink {E : Type*} [TopologicalSpace E] {f : X → E} (h : LocalChart f x)
    (hs : s ∈ 𝓝 x) :
    ∃ U : Opens X, x ∈ U ∧ ↑U ⊆ s ∧ IsOpenEmbedding ((U : Set X).domRestrict f) := by
  obtain ⟨V, hV, hx, hf⟩ := h
  obtain ⟨W, hW, hW', hx'⟩ := mem_nhds_iff.mp (inter_mem hs (hV.mem_nhds hx))
  have hWV : W ⊆ V := hW.trans inter_subset_right
  exact ⟨⟨W, hW'⟩, hx', hW.trans inter_subset_left, hf.comp
    (.inclusion hWV (hW'.preimage continuous_subtype_val))⟩

lemma LocalChart.box {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (h : LocalChart f x) (hs : s ∈ 𝓝 x) :
    ∃ U : Opens X, x ∈ U ∧ ↑U ⊆ s ∧ IsOpenEmbedding ((U : Set X).domRestrict f) ∧
      Convex ℝ (range ((U : Set X).domRestrict f)) := by
  obtain ⟨V, hx, hVs, hf⟩ := h.shrink hs
  have hx' : f x ∈ range ((V : Set X).domRestrict f) := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hf.isOpen_range _ hx'
  let U : Opens X := ⟨(V : Set X) ∩ f ⁻¹' Metric.ball (f x) r,
    (continuousOn_iff_continuous_domRestrict.mpr hf.continuous).isOpen_inter_preimage
      V.isOpen Metric.isOpen_ball⟩
  have hUV : U ≤ V := inter_subset_left
  refine ⟨U, ⟨hx, Metric.mem_ball_self hr⟩, fun _ hy => hVs (hUV hy),
    hf.comp (Opens.isOpenEmbedding_of_le hUV), ?_⟩
  have he : range ((U : Set X).domRestrict f) = Metric.ball (f x) r := by
    refine Subset.antisymm (range_subset_iff.mpr fun y => y.property.2) ?_
    intro y hy
    obtain ⟨z, rfl⟩ := hr' hy
    exact ⟨⟨z.1, z.2, hy⟩, rfl⟩
  rw [he]
  exact convex_ball _ _

end Yamabe.Cohomology.AlexanderSpanier

end

end OAI
