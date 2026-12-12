module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Compact isometry family
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open Bornology Metric

lemma range_bounded {Y : Type*} [MetricSpace Y] {P : Type*} [TopologicalSpace P] {Z : Type*}
    {D : Set Z} {K : Set P} {v : Z → P} {u : Z → Y}
    (g : P → Y → Y) (isom : ∀ p, Isometry (g p))
    (hk : IsCompact K) (h : ∀ z ∈ K, ∃ x, ContinuousWithinAt (fun p => g p x) K z)
    (hv : Set.MapsTo v D K) (hu : IsBounded (u '' D)) :
    IsBounded ((fun z => g (v z) (u z)) '' D) := by
  rw [← Set.inter_eq_self_of_subset_left (show D ⊆ v ⁻¹' K from hv)]
  refine hk.induction_on (by simp) (fun _ _ s t => t.subset
    (Set.image_mono (Set.inter_subset_inter_right _ (Set.preimage_mono s)))) ?_ ?_
  · intro _ _ s t
    rw [Set.preimage_union,Set.inter_union_distrib_left,Set.image_union]
    exact s.union t
  · intro z hz
    obtain ⟨x,h⟩ := h z hz
    obtain ⟨r,hr⟩ := hu.subset_closedBall x
    refine ⟨_,h (closedBall_mem_nhds _ zero_lt_one),
      (isBounded_closedBall (x := g z x) (r := r+1)).subset ?_⟩
    rintro _ ⟨w,⟨hw,hi⟩,rfl⟩
    exact (dist_triangle _ (g (v w) x) _).trans
      (add_le_add (((isom _).dist_eq ..).trans_le (hr ⟨w,hw,rfl⟩)) hi)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
