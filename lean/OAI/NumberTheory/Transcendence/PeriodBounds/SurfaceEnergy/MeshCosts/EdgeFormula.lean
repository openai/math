module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AnnularPartition
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.VertexCharts

/-!
# The same sector-to-edge formula on any face
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Set MeasureTheory MetricMesh Filter
open scoped NNReal

namespace Band

open scoped ContDiff
open Mesh

variable (σ : Turn)

lemma wt_fill (z j) : wt (σ.fill z) (σ j) = wt z j := by
  have h := σ.wt_fill z
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

lemma depth_fill (z) : depth (σ.fill z) = depth z := by
  have h : low (σ.fill z) = low z := by
    apply eq_of_forall_le_iff
    intro r
    rw [le_low, σ.surjective.forall, le_low]
    simp only [wt_fill]
  unfold depth
  rw [h]

lemma pull_fill (z j) : wt (pull (σ.fill z)) (σ j) = wt (pull z) j := by
  rw [wt_pull,wt_pull,depth_fill,wt_fill]

lemma lane_fill (z j) : σ.fill z ∈ lane (σ j) ↔ z ∈ lane j := by
  simp only [lane,mem_ofPred_eq,wt_fill]
  rw [σ.surjective.forall]
  simp only [Ne, σ.injective.eq_iff,wt_fill]

lemma strap_fill (j) : σ.fill '' strap j = strap (σ j) := by
  ext z
  obtain ⟨z,rfl⟩ := Function.RightInverse.surjective σ.fill_pair z
  rw [(Function.LeftInverse.injective σ.pair_fill).mem_set_image]
  simp only [strap,pad,mem_inter_iff,mem_ofPred_eq,lane_fill,depth_fill]

variable {ι : Type} (M : Mesh ι) (e : Edge ι)

def latch : ℂ → ℂ := Turn.fill (M.ends e)

lemma latch_smooth : ContDiff ℝ ∞ (latch M e) := by
  unfold latch Turn.fill
  fun_prop

lemma latch_det (z) : (fderiv ℝ (latch M e) z).det = M.sign e.1 := by
  unfold latch Turn.fill
  rw [fderiv_const_add,ContinuousLinearMap.fderiv]
  exact det_frame M e

lemma latch_injective : Function.Injective (latch M e) :=
  Function.LeftInverse.injective (Turn.pair_fill _)

lemma latch_depth (z) : depth (latch M e z) = depth z := depth_fill _ _

lemma latch_image : latch M e '' strap 2 = strap (e.2+2) := by
  rw [latch,strap_fill,ends_two]

lemma latch_pull {z} (hz : z ∈ lane 2) :
    pull (latch M e z) = M.side e (wt (pull z) 1) := by
  have a := pull_fill (M.ends e) z 2
  rw [ends_two,lane_edge hz] at a
  rw [latch, ← pull_fill (M.ends e), ends_one]
  exact M.eq_side a

end Band

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
