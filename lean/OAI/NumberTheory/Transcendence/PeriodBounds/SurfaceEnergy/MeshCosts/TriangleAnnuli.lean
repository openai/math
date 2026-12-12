module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Triangle
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.LipschitzComposition
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Rings about triangles

Throughout the ring proof, we use barycentric coordinates. The
minimum coordinate (or its negative) as a function of a point
is a convenient measure of distance to the boundary; outside,
its level sets are similar concentric triangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open Set MeasureTheory MetricMesh Filter
open scoped NNReal

namespace Band

def low (z : ℂ) := min (wt z 0) (min (wt z 1) (wt z 2))

lemma low_lip : LipschitzWith 2 low := by
  unfold low
  simpa only [max_self] using (lipschitz_wt_apply 0).min
    ((lipschitz_wt_apply 1).min (lipschitz_wt_apply 2))

lemma le_low {z r} : r ≤ low z ↔ ∀ j, r ≤ wt z j := by
  rw [low, le_min_iff, le_min_iff, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rfl

lemma low_nonneg {z} : 0 ≤ low z ↔ z ∈ patch :=
  le_low.trans mem_patch_iff.symm

def depth (z) := max 0 (-low z)

lemma depth_nn (z) : 0 ≤ depth z := le_max_left ..

lemma depth_lip : LipschitzWith 2 depth := low_lip.neg.const_max 0

def pad := {z | depth z ≤ 1}

lemma depth_zero {z} (h : z ∈ patch) : depth z = 0 :=
  max_eq_left (neg_nonpos.mpr (low_nonneg.mpr h))

lemma pad_patch : patch ⊆ pad :=
  fun _ h => (depth_zero h).le.trans zero_le_one

lemma pad_compact : IsCompact pad := by
  refine (isCompact_closedBall (0 : ℂ) 6).of_isClosed_subset
    (isClosed_le depth_lip.continuous continuous_const) (fun z hz => ?_)
  have hn : -low z ≤ 1 := (le_max_right _ _).trans hz
  have h := le_low.mp (show -1 ≤ low z by linarith)
  have a := h 0
  have b := h 1
  have c := h 2
  simp only [wt] at a b c
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    ((add_le_add (abs_le.mpr (show -3 ≤ z.re ∧ z.re ≤ 3 by constructor <;> linarith))
      (abs_le.mpr (show -3 ≤ z.im ∧ z.im ≤ 3 by constructor <;> linarith))).trans (by norm_num))

def fold (p : ℝ × ℂ) :=
  (1 + 3 * p.1)⁻¹ • p.2 + (1 - (1 + 3 * p.1)⁻¹) • core

/-- Retract to the triangle. -/
def pull (z) := fold (depth z,z)

lemma pull_patch {z} (hz : z ∈ patch) : pull z = z := by simp [pull,fold,depth_zero hz]

lemma wt_pull (z j) : wt (pull z) j = (wt z j + depth z) / (1 + 3 * depth z) := by
  unfold pull fold
  rw [wt_combo _ _ _ _ (by ring), wt_core]
  have h := depth_nn z
  field_simp
  ring

lemma pull_mem (z) : pull z ∈ patch := by
  refine mem_patch_iff.mpr (fun j => ?_)
  rw [wt_pull]
  have h := depth_nn z
  have l : -low z ≤ depth z := le_max_right ..
  exact div_nonneg (by linarith [le_low.mp (le_refl (low z)) j]) (by positivity)

lemma pull_lip : LocallyLipschitzOn univ pull := by
  let s : Set (ℝ × ℂ) := Ici 0 ×ˢ univ
  have ne (p : ℝ × ℂ) (h : p ∈ s) : 1 + 3 * p.1 ≠ 0 := by
    have : 0 ≤ p.1 := h.1
    positivity
  have cp : ContDiffOn ℝ 1 fold s := by
    unfold fold
    fun_prop (disch := apply ne; assumption)
  exact ll_comp (cp.locallyLipschitzOn ((convex_Ici _).prod convex_univ))
    (depth_lip.prodMk LipschitzWith.id).locallyLipschitz.locallyLipschitzOn
    (fun z _ => ⟨depth_nn z,trivial⟩)

end Band

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
