module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.RadiusVariation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.FluxUniqueness


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

open Tangent
variable {X : Type*} [MetricSpace X] [Space X]

structure Tonic (o : X) (f : ℝ → X) (h M : ℝ) : Prop where
  pos : 0 < h
  split : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ h →
    dist (f s) (radial o (f t) (s / t)) ≤ M * s * t

namespace Tonic

variable {o : X} {f : ℝ → X} {h M s t : ℝ}

lemma close (H : Tonic o f h M) (hs : 0 < s) (lt : s < t) (ht : t ≤ h) :
    dist (tick o f s) (tick o f t) ≤ M * t := by
  have tp := hs.trans lt
  have i : s / t ∈ I := ⟨by positivity, (div_le_one tp).2 lt.le⟩
  have b := H.split hs lt ht
  rw [radial_eq _ _ i] at b
  have a := (dist_log_le o _ _).trans b
  rw [log_chord] at a
  have k := mul_le_mul_of_nonneg_left a (inv_nonneg.mpr hs.le)
  rwa [← dist_scale _ _ (by positivity), scale_scale _ (by positivity) i.1,
    show s⁻¹ * (s/t) = t⁻¹ by field_simp, show s⁻¹ * (M*s*t) = M*t by field_simp] at k

private lemma tick0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

lemma ticks (H : Tonic o f h M) :
    Tendsto (tick o f) (𝓝[>] 0) (𝓝 (initialVelocity o f)) := by
  apply Cauchy.le_nhds_lim
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have h0 := tick0.const_mul M
  rw [mul_zero] at h0
  let K := {s | s ∈ Ioo 0 h ∧ M*s < ε}
  refine ⟨tick o f '' K, image_mem_map ?_, ?_⟩
  · exact inter_mem (Ioo_mem_nhdsGT H.pos) (h0 (gt_mem_nhds hε))
  · rintro _ ⟨s, ⟨hs, ms⟩, rfl⟩ _ ⟨t, ⟨ht, mt⟩, rfl⟩
    rcases lt_trichotomy s t with l|rfl|l
    · exact (H.close hs.1 l ht.2.le).trans_lt mt
    · rwa [dist_self]
    · rw [dist_comm]
      exact (H.close ht.1 l hs.2.le).trans_lt ms

lemma error (H : Tonic o f h M) (ht : t ∈ Ioc 0 h) :
    dist (initialVelocity o f) (tick o f t) ≤ M*t :=
  le_of_tendsto (H.ticks.dist tendsto_const_nhds)
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.1)).mono fun _ hs => H.close hs.1 hs.2 ht.2)

lemma speed (H : Tonic o f h M) :
    Tendsto (fun s => dist o (f s) / s) (𝓝[>] 0) (𝓝 (size (initialVelocity o f))) := by
  refine ((continuous_size.tendsto _).comp H.ticks).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Function.comp_apply, tick, size_scale _ (by positivity), size_log, inv_mul_eq_div]

lemma speedSq (H : Tonic o f h M) :
    Tendsto (fun s => dist o (f s)^2 / (2*s)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tick0.div_const 2).mul (H.speed.pow 2)
  rw [zero_div, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  field_simp

private lemma radial_cross (o x y : X) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s => cross o y o (radial o x (s*r)) / s) (𝓝[>] 0)
      (𝓝 (pair (log o y) (scale r (log o x)))) := by
  have h := (tick0.mul_const ((r * dist o x)^2/2)).sub (first o x y hr.le)
  rw [zero_mul, zero_sub, neg_neg, Tangent.pair_comm] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hr)] with s hs
  rw [cross, radial_left _ _ ⟨(mul_pos hs.1 hr).le, (le_div_iff₀ hr).mp (by simpa using hs.2.le)⟩,
    dist_comm y, dist_comm y, dist_self]
  have := hs.1
  field_simp
  ring

lemma fixed (H : Tonic o f h M) (y : X) :
    Tendsto (fun s => cross o y o (f s) / s) (𝓝[>] 0)
      (𝓝 (pair (log o y) (initialVelocity o f))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have sm := (tick0.const_mul M).const_mul (dist o y)
  rw [mul_zero, mul_zero] at sm
  obtain ⟨t, ht, tm⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT H.pos)).and
    (sm.eventually (gt_mem_nhds (show 0 < ε/3 by positivity)))).exists
  have ep := abs_sub_pair_le (initialVelocity o f) (tick o f t) (log o y)
  rw [size_log] at ep
  replace ep := (ep.trans (mul_le_mul_of_nonneg_left (H.error ⟨ht.1,ht.2.le⟩) dist_nonneg)).trans_lt tm
  filter_upwards [Ioo_mem_nhdsGT ht.1,
    Metric.tendsto_nhds.mp (radial_cross o (f t) y (inv_pos.mpr ht.1)) (ε/3) (by positivity)]
    with s hs a
  have b : |cross o y (radial o (f t) (s/t)) (f s) / s| < ε/3 := by
    refine lt_of_le_of_lt ?_ tm
    rw [abs_div, abs_of_pos hs.1, div_le_iff₀ hs.1]
    refine (abs_cross_le ..).trans ?_
    rw [mul_assoc, dist_comm _ (f s), show M*t*s=M*s*t by ring]
    exact mul_le_mul_of_nonneg_left (H.split hs.1 hs.2 ht.2.le) dist_nonneg
  rw [← div_eq_mul_inv, Real.dist_eq] at a
  unfold tick at ep
  rw [cross_add _ _ _ _ (radial o (f t) (s/t)), add_div, Real.dist_eq]
  rw [abs_lt] at a b ep ⊢
  constructor <;> linarith only [a,b,ep]

lemma cross_le_pair (o y x : X) :
    cross o y o x ≤ pair (log o y) (log o x) := by
  rw [cross, pair, size_log, size_log, dist_self, dist_comm y]
  have h := pow_le_pow_left₀ dist_nonneg (dist_log_le o y x) 2
  linarith

lemma cross_radial (o y x : X) {r : ℝ} (hr : r ∈ I) :
    r * cross o y o x ≤ cross o (radial o y r) o x := by
  rw [cross, cross, dist_self, dist_comm y, dist_comm y,
    dist_comm (radial ..), radial_left _ _ hr, dist_comm (radial ..), dist_comm o x]
  linear_combination (radial_cn o y x hr) / 2

/-- The cross-difference limit with a variable comparison-arm length. -/
lemma feels (H : Tonic o f h M) (y : X) {r : ℝ → ℝ}
    (hr : ∀ᶠ s in 𝓝[>] 0, r s ∈ Ioc 0 1) :
    Tendsto (fun s => cross o (radial o y (r s)) o (f s) / (r s*s)) (𝓝[>] 0)
      (𝓝 (pair (log o y) (initialVelocity o f))) := by
  have c : Continuous (pair (log o y)) := continuous_pair continuous_const continuous_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (H.fixed y)
    ((c.tendsto _).comp H.ticks)
  · filter_upwards [self_mem_nhdsWithin, hr] with s (hs : 0<s) hp
    rw [← div_div]
    refine div_le_div_of_nonneg_right ((le_div_iff₀' hp.1).mpr ?_) hs.le
    exact cross_radial _ _ _ ⟨hp.1.le,hp.2⟩
  · filter_upwards [self_mem_nhdsWithin, hr] with s (hs : 0<s) hp
    rw [Function.comp_apply, tick, pair_scale_right _ _ (by positivity), inv_mul_eq_div,
      ← div_div]
    refine div_le_div_of_nonneg_right ((div_le_iff₀' hp.1).mpr ?_) hs.le
    rw [radial_eq _ _ ⟨hp.1.le,hp.2⟩]
    exact (cross_le_pair ..).trans_eq (by rw [log_chord, pair_scale_left _ _ hp.1.le])

/-- Two-arm first-order expansion about possibly different endpoints. -/
lemma firstTwo {p : X} {g : ℝ → X} {k N : ℝ} (H : Tonic o f h M) (G : Tonic p g k N) :
    Tendsto (fun s => (dist (f s) (g s)^2 - dist o p ^ 2) / (2*s)) (𝓝[>] 0)
      (𝓝 (-pair (log o p) (initialVelocity o f) - pair (log p o) (initialVelocity p g))) := by
  have z : Tendsto (fun s => cross o (f s) p (g s) / s) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have k := tick0.mul (H.speed.mul G.speed)
    rw [zero_mul] at k
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ k
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    exact (abs_cross_le ..).trans_eq (by field_simp)
  have k := ((((H.fixed p).neg.sub (G.fixed o)).sub z).add H.speedSq).add G.speedSq
  rw [sub_zero,add_zero,add_zero] at k
  refine k.congr fun s => ?_
  rw [cross,cross,cross,dist_self,dist_self,dist_comm p o,dist_comm p (f s)]
  ring

end Tonic

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
