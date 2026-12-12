module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.TriangleAnnuli
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Partitioning a ring
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Set MeasureTheory MetricMesh Filter
open scoped NNReal

namespace Band

variable {j k : Fin 3} {z : ℂ}

/-- The (unbounded) sector for the side opposite corner j. -/
def lane (j : Fin 3) : Set ℂ :=
  {z | wt z j < 0 ∧ ∀ k, j ≠ k → wt z j < wt z k}

lemma lane_open (j) : IsOpen (lane j) := by
  unfold lane
  simp only [ofPred_and, ofPred_forall]
  exact (isOpen_lt (continuous_wt j) continuous_const).inter
    (isOpen_iInter_of_finite (fun _ => isOpen_iInter_of_finite (fun _ =>
      isOpen_lt (continuous_wt _) (continuous_wt _))))

lemma off_patch (h : z ∈ lane j) : z ∉ patch :=
  fun hz => (wt_nonneg hz j).not_gt h.1

def strap (j : Fin 3) : Set ℂ := pad ∩ lane j

lemma strap_meas (j) : MeasurableSet (strap j) :=
  pad_compact.measurableSet.inter (lane_open _).measurableSet

lemma lane_depth (h : z ∈ lane j) : depth z = -wt z j := by
  have lo : low z = wt z j := by
    refine le_antisymm (le_low.mp le_rfl j) (le_low.mpr fun k => ?_)
    rcases eq_or_ne j k with rfl | ne
    · exact le_rfl
    · exact (h.2 k ne).le
  rw [depth,lo]
  exact max_eq_right (neg_nonneg.mpr h.1.le)

lemma lane_edge (h : z ∈ lane j) : wt (pull z) j = 0 := by
  rw [wt_pull,lane_depth h,add_neg_cancel,zero_div]

lemma tie_null (ne : j ≠ k) : volume {z | wt z j = wt z k} = 0 := by
  have eq (c : ℝ) (x y z : ℂ) i :
      wt (c • (x-y) + z) i = c * (wt x i - wt y i) + wt z i := by
    fin_cases i <;> simp [wt]
    ring
  let s : AffineSubspace ℝ ℂ :=
    ⟨{z | wt z j = wt z k}, by
      intro c x y z hx hy hz
      change wt (c • (x-y) + z) j = wt (c • (x-y) + z) k
      simp only [mem_ofPred_eq] at hx hy hz
      rw [eq,eq,hx,hy,hz]⟩
  refine Measure.addHaar_affineSubspace _ s (fun h => ?_)
  have hc : corner j ∈ s := h.symm ▸ (show corner j ∈ (⊤ : AffineSubspace ℝ ℂ) from trivial)
  change wt (corner j) j = wt (corner j) k at hc
  simp [ne] at hc

lemma patch_disjoint : Disjoint patch (⋃ j, strap j) :=
  Set.disjoint_left.mpr fun _ hp h =>
    let ⟨_,hs⟩ := mem_iUnion.mp h
    off_patch hs.2 hp

lemma strap_disjoint : Pairwise (Function.onFun Disjoint strap) :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ h h' =>
    (h.2.2 _ ne).not_gt (h'.2.2 _ (Ne.symm ne))

lemma straps_subset : (⋃ j, strap j) ⊆ pad := iUnion_subset (fun _ => inter_subset_left)

lemma pad_ae : pad =ᵐ[volume] (patch ∪ ⋃ j, strap j : Set ℂ) := by
  have ht : ∀ᵐ z ∂volume, ∀ j k, j ≠ k → wt z j ≠ wt z k := by
    simp only [ae_all_iff]
    intro j k ne
    simpa only [ae_iff,Ne,not_not] using tie_null ne
  filter_upwards [ht] with z hz
  refine propext ⟨fun h => ?_, fun h => union_subset pad_patch straps_subset h⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (wt z) Finset.univ_nonempty
  rcases lt_or_ge (wt z j) 0 with lt|ge
  · exact .inr (mem_iUnion.mpr ⟨j, h, lt,
      fun k ne => lt_of_le_of_ne (hj _ (Finset.mem_univ _)) (hz j k ne)⟩)
  · exact .inl (mem_patch_iff.mpr fun _ => ge.trans (hj _ (Finset.mem_univ _)))

end Band

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
