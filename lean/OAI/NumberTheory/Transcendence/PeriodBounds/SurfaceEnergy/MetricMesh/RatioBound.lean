module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts

/-!
## Short form of the ratio bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology WeakCalculus
open scoped NNReal

variable {C α : ℝ} {φ : ℂ ≃ₜ ℂ}

lemma hook (hc : 0 ≤ C) (ha : α ∈ Ioo (0:ℝ) 1)
    (hφ : Quasisym C α φ)
    {s} (hs : s ∈ Icc (0:ℝ) 1)
    {x y z} (h : dist x y ≤ s * dist x z) :
    dist (φ x) (φ y) ≤ C * s ^ α * dist (φ x) (φ z) := by
  by_cases e : x = z
  · have e' : x = y := dist_le_zero.mp (by simpa [e] using h)
    simp [←e, ←e']
  rw [← div_le_iff₀ (dist_pos.mpr (φ.injective.ne e))]
  apply (hφ x y z e).trans
  have h0 := hs.1
  have ha' := ha.1
  have hs' := (div_le_iff₀ (dist_pos.mpr e)).mpr h
  refine mul_le_mul_of_nonneg_left (max_le
    (Real.rpow_le_rpow (by positivity) hs' ha'.le) ?_) hc
  refine (Real.rpow_le_rpow (by positivity) hs' (inv_nonneg.mpr ha'.le)).trans ?_
  rcases h0.eq_or_lt with rfl | h0
  · simp [Real.zero_rpow,ha'.ne']
  exact Real.rpow_le_rpow_of_exponent_ge h0 hs.2 (ha.2.le.trans ((one_le_inv₀ ha').mpr ha.2.le))

lemma hook_germ (hc : 0 ≤ C) (ha : α ∈ Ioo (0:ℝ) 1)
    (hφ : Quasisym C α φ) (x : ℂ) :
    ∃ K : ℝ≥0, ∃ D ∈ 𝓝 x, ∀ y ∈ D, ∀ z ∈ D,
      dist (φ y) (φ z) ≤ K * dist y z ^ α := by
  let u := x + 2
  let R := dist (φ x) (φ u) + 1
  have h0 : 1 < dist x u := by norm_num [u,dist_eq_norm_sub]
  have hd : {y | 1 < dist y u} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds h0
  have he : {y | dist (φ y) (φ u) < R} ∈ 𝓝 x :=
    (isOpen_lt (show Continuous (fun y => dist (φ y) (φ u)) by fun_prop) continuous_const).mem_nhds
      (lt_add_one (dist (φ x) (φ u)))
  refine ⟨⟨C * R, by unfold R; positivity⟩,_,
    inter_mem (Metric.ball_mem_nhds x (half_pos zero_lt_one)) (inter_mem hd he),?_⟩
  rintro y ⟨dy,hy,hy'⟩ z ⟨dz,-⟩
  have small : dist y z < 1 :=
    (dist_triangle y x z).trans_lt (by
      simpa only [dist_comm z,add_halves] using add_lt_add (Metric.mem_ball.mp dy) (Metric.mem_ball.mp dz))
  refine (hook hc ha hφ ⟨dist_nonneg,small.le⟩
    (le_mul_of_one_le_right dist_nonneg (show 1 < dist y u from hy).le)).trans ?_
  rw [mul_right_comm]
  change _ ≤ C * R * _
  gcongr
  exact (show dist (φ y) (φ u) < R from hy').le

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
