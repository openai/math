module

public import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Obtaining directions

A criterion of asymptotic radial coherence uniform over all pairs of large radii
gives a direction tracking a path, via completeness. In particular a single ray
gives a direction.
-/

@[expose] public section

open Filter Set Topology
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [MetricSpace X]

/-- A direction tracks a path at sublinear error. -/
def Tits.Tracks (ξ : Tits X) (f : ℝ → X) : Prop :=
  ∀ x : X, Tendsto (fun t ↦ dist (f t) (ξ.ray x t) / t) atTop (𝓝 0)

namespace Tits

lemma tracks (ξ : Tits X) {f : ℝ → X} (x : X)
    (h : Tendsto (fun t ↦ dist (f t) (ξ.ray x t) / t) atTop (𝓝 0)) :
    Tracks ξ f := by
  intro y
  have hy : Tendsto (fun t : ℝ ↦ dist x y / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have H := h.add hy
  rw [add_zero] at H
  refine squeeze_zero' ?_ ?_ H
  · filter_upwards [eventually_gt_atTop 0] with t ht using (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((dist_triangle ..).trans
      (add_le_add le_rfl (ξ.ray_dist_le ..))) ht.le

lemma tracks_ray (ξ : Tits X) (x : X) : Tracks ξ (ξ.ray x) :=
  tracks ξ x (by simp)

variable [CAT0 X]

lemma Tracks.tendsto {ξ η : Tits X} {f g : ℝ → X} (hf : Tracks ξ f) (hg : Tracks η g) :
    Tendsto (fun t ↦ dist (f t) (g t) / t) atTop (𝓝 (dist ξ η)) := by
  let x := f 0
  have h := (hf x).add (hg x)
  have h₁ := (tendsto_ratio ξ η x x).sub h
  have h₂ := (tendsto_ratio ξ η x x).add h
  rw [add_zero, sub_zero] at h₁
  rw [add_zero, add_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← add_div, ← sub_div]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm (f t) (ξ.ray x t)]
    linarith [dist_triangle4 (ξ.ray x t) (f t) (g t) (η.ray x t)]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm (g t) (η.ray x t)]
    linarith [dist_triangle4 (f t) (ξ.ray x t) (η.ray x t) (g t)]

lemma Tracks.unique {ξ η : Tits X} {f : ℝ → X} (hf : Tracks ξ f) (hg : Tracks η f) :
    ξ = η :=
  dist_eq_zero.mp (tendsto_nhds_unique (hf.tendsto hg) (by simp))

end Tits

/-- Asymptotic radial coherence uniform over all pairs of large radii. -/
def RayCoherent (o : X) (f : ℝ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ t, s ≤ t →
    dist (f s) (interp o (f t) (s / t)) ≤ s * ε

variable [CAT0 X] {f : ℝ → X} {o : X}

lemma IsGeoRay.coherent (hf : IsGeoRay f) : RayCoherent (f 0) f := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 0] with s hs
  intro t ht
  rw [hf.interp_zero hs ht, dist_self]
  exact mul_nonneg hs hε.le

lemma RayCoherent.change (hf : RayCoherent o f) (x : X) : RayCoherent x f := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, hf (ε/2) (by positivity),
    eventually_ge_atTop (dist o x / (ε/2))] with s hs h h'
  intro t ht
  have h1 := div_nonneg hs.le (hs.trans_le ht).le
  have h2 := dist_interp_interp_le o (f t) x (f t) h1
    ((div_le_one (hs.trans_le ht)).mpr ht)
  rw [dist_self, mul_zero] at h2
  rw [div_le_iff₀ (by positivity)] at h'
  refine (dist_triangle ..).trans ((add_le_add (h t ht) h2).trans ?_)
  nlinarith [show 0 ≤ dist o x from dist_nonneg]

variable [CompleteSpace X]

lemma RayCoherent.converges (hf : RayCoherent o f) (x : X) (u : ℝ) :
    ∃ p, Tendsto (fun t ↦ interp x (f t) (u / t)) atTop (𝓝 p) := by
  rcases le_or_gt u 0 with hu | hu
  · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (interp_of_nonpos _ _ (div_nonpos_of_nonpos_of_nonneg hu ht.le)).symm
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨by infer_instance, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop u).and
    (hf.change x (ε/3/u) (by positivity))).exists
  let p := interp x (f s) (u / s)
  refine ⟨{q | dist p q ≤ ε/3}, ?_, ?_⟩
  · rw [mem_map]
    filter_upwards [eventually_ge_atTop s] with t ht
    have spos := hu.trans_le hs
    have tpos := spos.trans_le ht
    have h1 := div_nonneg hu.le spos.le
    have h2 := (div_le_one spos).mpr hs
    have h := dist_interp_interp_le x (f s) x (interp x (f t) (s / t)) h1 h2
    rw [interp_interp_left _ _ (by positivity) ((div_le_one tpos).mpr ht) h1 h2,
      show u/s * (s/t) = u/t by field_simp, dist_self, mul_zero, zero_add] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hs' t ht) h1).trans ?_)
    exact le_of_eq (by field_simp)
  · intro a ha b hb
    simp only [mem_ofPred] at ha hb
    rw [dist_comm] at ha
    linarith [dist_triangle a p b]

lemma RayCoherent.tracked (hf : RayCoherent o f) : ∃ ξ : Tits X, ξ.Tracks f := by
  choose g hg using hf.converges
  let a := dist (g o 1) o
  have ha : Tendsto (fun t ↦ dist o (f t) / t) atTop (𝓝 a) := by
    refine ((hg o 1).dist tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h := zero_lt_one.trans_le ht
    rw [dist_interp_left _ _ (by positivity) ((div_le_one h).mpr ht),
      one_div, inv_mul_eq_div]
  have ha' (x : X) : Tendsto (fun t ↦ dist x (f t) / t) atTop (𝓝 a) := by
    have h : Tendsto (fun t : ℝ ↦ dist o x / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h₁ := ha.sub h
    have h₂ := ha.add h
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [dist_triangle o x (f t)]) ht.le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [← add_div, add_comm, dist_comm o x]
      exact div_le_div_of_nonneg_right (dist_triangle ..) ht.le
  have hn (x : X) {u : ℝ} (hu : u ≤ 0) : g x u = x := by
    refine tendsto_nhds_unique (hg _ _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (interp_of_nonpos _ _ (div_nonpos_of_nonpos_of_nonneg hu ht.le)).symm
  have hl (x y : X) (u : ℝ) : dist (g x u) (g y u) ≤ dist x y := by
    rcases le_or_gt u 0 with hu | hu
    · rw [hn _ hu, hn _ hu]
    apply le_of_tendsto ((hg x u).dist (hg y u))
    filter_upwards [eventually_ge_atTop u] with t ht
    have h := hu.trans_le ht
    have h' := div_nonneg hu.le h.le
    refine (dist_interp_interp_le _ _ _ _ h' ((div_le_one h).mpr ht)).trans ?_
    rw [dist_self, mul_zero, add_zero]
    exact mul_le_of_le_one_left dist_nonneg (by linarith)
  have hd (x : X) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      dist (g x u) (g x v) = |u - v| * a := by
    refine tendsto_nhds_unique ((hg x u).dist (hg x v)) (((ha' x).const_mul _).congr' ?_)
    filter_upwards [eventually_gt_atTop u, eventually_ge_atTop v] with t ht ht'
    have h := hu.trans_lt ht
    rw [dist_interp_interp _ _ (by positivity) ((div_le_one h).mpr ht.le)
      (by positivity) ((div_le_one h).mpr ht'), ← sub_div, abs_div, abs_of_pos h,
      div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨⟨g, hn, hl, a, dist_nonneg, hd⟩, Tits.tracks _ o ?_⟩
  change Tendsto (fun t ↦ dist (f t) (g o t) / t) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf (ε / 2) (by positivity), eventually_gt_atTop 0] with s hs h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ((div_le_iff₀' h).mpr ?_) (half_lt_self hε)
  apply le_of_tendsto (tendsto_const_nhds.dist (hg o s))
  filter_upwards [eventually_ge_atTop s] with t ht using hs t ht

lemma IsGeoRay.titsEnd_ray (hf : IsGeoRay f) {t : ℝ} (ht : 0 ≤ t) :
    (titsEnd f).ray (f 0) t = f t := by
  have h : ∃ ξ : Tits X, ∀ t, 0 ≤ t → ξ.ray (f 0) t = f t := by
    obtain ⟨ξ, hξ⟩ := hf.coherent.tracked
    exact ⟨ξ, fun t ht ↦ (hf.asymptotic ξ (f 0) (hξ _) ht).symm⟩
  exact Classical.epsilon_spec h t ht

lemma IsGeoRay.speed (hf : IsGeoRay f) :
    dist (titsEnd f) 0 = dist (f 1) (f 0) := by
  simpa only [hf.titsEnd_ray zero_le_one, one_mul] using
    ((titsEnd f).dist_ray_base (f 0) zero_le_one).symm

namespace Tits

@[simp] lemma titsEnd_ray (ξ : Tits X) (x : X) :
    titsEnd (ξ.ray x) = ξ := by
  refine Tits.unique x fun t ht ↦ ?_
  simpa only [ray_zero] using (ξ.isGeoRay x).titsEnd_ray ht

instance completeSpace : CompleteSpace (Tits X) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  cases isEmpty_or_nonempty X
  · refine ⟨0, tendsto_const_nhds.congr ?_⟩
    intro n
    ext x
    exact isEmptyElim x
  obtain ⟨o⟩ := ‹Nonempty X›
  have h (t : ℝ) : ∃ p : X, Tendsto (fun n ↦ (u n).ray o t) atTop (𝓝 p) := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨o, by simp [ray_nonpos _ _ ht]⟩
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / t) (by positivity)
    exact ⟨N, fun m hm n hn ↦ (dist_ray_le _ _ _ ht.le).trans_lt
      ((lt_div_iff₀' ht).mp (hN m hm n hn))⟩
  choose f hf using h
  have hfr : IsGeoRay f := by
    intro s t hs ht
    exact tendsto_nhds_unique ((hf s).dist (hf t))
      ((((hf 1).dist (hf 0)).const_mul _).congr fun n ↦ ((u n).isGeoRay o hs ht).symm)
  refine ⟨titsEnd f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
  refine ⟨N, fun m hm ↦ lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply le_of_tendsto (tendsto_ratio _ _ o (f 0))
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hfr.titsEnd_ray ht.le, div_le_iff₀' ht]
  apply le_of_tendsto (tendsto_const_nhds.dist (hf t))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (dist_ray_le _ _ _ ht.le).trans
    (mul_le_mul_of_nonneg_left (hN m hm n hn).le ht.le)

end Tits
end OAI.NumberTheory.Langlands
