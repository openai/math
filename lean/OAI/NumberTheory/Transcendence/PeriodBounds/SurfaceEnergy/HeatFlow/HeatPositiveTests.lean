module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWeakInequality

/-!
# Nonnegative compact tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open InnerProductSpace MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open scoped Laplacian

structure Torch (K : Set ℂ) (φ : ℂ → ℝ) : Prop where
  diff : ContDiff ℝ 2 φ
  out ⦃z⦄ (hz : z ∉ K) : φ z = 0
  nonneg (z) : 0 ≤ φ z

namespace Torch
variable {K : Set ℂ} {φ : ℂ → ℝ}
lemma cont (h : Torch K φ) : Continuous φ := h.diff.continuous

lemma supp (h : Torch K φ) (hk : IsCompact K) : tsupport φ ⊆ K :=
  closure_minimal (fun _ hz => by_contra fun n => hz (h.out n)) hk.isClosed

lemma lap_cont (h : Torch K φ) : Continuous (Δ φ) := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have c := h.diff.continuous_iteratedFDeriv (m := 2) le_rfl
  exact (c.eval continuous_const).add (c.eval continuous_const)

lemma lap_out (h : Torch K φ) (hk : IsCompact K) {z} (hz : z ∉ K) : Δ φ z = 0 := by
  have he : φ =ᶠ[𝓝 z] fun _ => 0 := (hk.isClosed.isOpen_compl.eventually_mem hz).mono
    fun _ hn => h.out hn
  simpa using (laplacian_congr_nhds he).self_of_nhds

lemma smul (h : Torch K φ) {ε : ℝ} (he : 0 ≤ ε) : Torch K (ε • φ) :=
  ⟨contDiff_const.smul h.diff,fun _ hz => by simp [h.out hz],fun z => mul_nonneg he (h.nonneg z)⟩

lemma shrink (h : Torch K φ) (hk : IsCompact K) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z, (ε • φ) z ≤ 1 := by
  obtain ⟨M,hM⟩ := (hk.image h.cont).bddAbove
  have ht : Tendsto (fun ε : ℝ => ε * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).mul_const M
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds zero_lt_one)] with ε he hle z
  by_cases hz : z ∈ K
  · exact (mul_le_mul_of_nonneg_left (hM (mem_image_of_mem φ hz))
      (le_of_lt (show 0 < ε from he))).trans (le_of_lt hle)
  · simp [h.out hz]

end Torch

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
