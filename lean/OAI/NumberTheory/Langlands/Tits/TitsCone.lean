module

public import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The cone structure at infinity

Interpolation is obtained by tracking the pointwise interpolation of rays.
-/

public section

open Filter Set Topology
namespace OAI.NumberTheory.Langlands.Tits

variable {X : Type*} [MetricSpace X]

instance [IsEmpty X] : Subsingleton (Tits X) where
  allEq _ _ := by ext x; exact isEmptyElim x

variable [CAT0 X] {a : ℝ}

/-- Pointwise interpolation of rays is asymptotically radially coherent,
as the distance ratio stabilizes. -/
lemma rayCoherent_interp (ξ η : Tits X) (x : X) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    RayCoherent x (fun t ↦ interp (ξ.ray x t) (η.ray x t) a) := by
  let f (t : ℝ) := interp (ξ.ray x t) (η.ray x t) a
  intro ε hε
  have h := (((ξ.tendsto_ratio η x x).pow 2).const_sub (dist ξ η ^ 2)).const_mul (a*(1-a))
  rw [sub_self, mul_zero] at h
  filter_upwards [eventually_gt_atTop 0,
    h.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with s hs he
  intro t hst
  have ht := hs.trans_le hst
  have h0 := div_nonneg hs.le ht.le
  have h1 := (div_le_one ht).mpr hst
  let p := interp x (f t) (s / t)
  have h' (ζ : Tits X) (b : ℝ) (hb : 0 ≤ b)
      (hζ : dist (f t) (ζ.ray x t) = b * dist (ξ.ray x t) (η.ray x t)) :
      dist p (ζ.ray x s) ≤ b * (s * dist ξ η) := by
    have h2 := dist_interp_interp_le x (f t) x (ζ.ray x t) h0 h1
    rw [interp_ray_div _ _ hs.le hst, dist_self, mul_zero, zero_add, hζ] at h2
    refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (dist_ray_le ξ η x ht.le) hb) h0).trans ?_)
    exact le_of_eq (by field_simp)
  rw [dist_comm]
  apply le_of_sq_le_sq _ (mul_nonneg hs.le hε.le)
  refine (dist_interp_sq_le_of_le ha ha' (h' ξ _ ha (dist_interp_left _ _ ha ha'))
    (h' η _ (sub_nonneg.mpr ha') (dist_interp_right _ _ ha ha'))).trans ?_
  rw [mul_pow s ε]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he.le (sq_nonneg s))
  exact le_of_eq (by field_simp)

variable [CompleteSpace X]

lemma exists_trackingComparison (ξ η : Tits X) (x : X) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ ζ : Tits X, ζ.Tracks (fun t ↦ interp (ξ.ray x t) (η.ray x t) a) ∧
      IsComparisonPoint ξ η a ζ := by
  obtain ⟨ζ, hζ⟩ := (rayCoherent_interp ξ η x ha ha').tracked
  refine ⟨ζ, hζ, fun ω ↦ ?_⟩
  refine le_of_tendsto_of_tendsto ((hζ.tendsto (ω.tracks_ray x)).pow _)
    (((((ξ.tendsto_ratio ω x x).pow _).const_mul _).add
      (((η.tendsto_ratio ω x x).pow _).const_mul _)).sub
        (((ξ.tendsto_ratio η x x).pow _).const_mul _)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  field_simp
  exact dist_interp_sq_le _ _ _ ha ha'

instance : CAT0 (Tits X) where
  comparison ξ η _ ha ha' := by
    cases isEmpty_or_nonempty X
    · refine ⟨ξ, fun ω ↦ ?_⟩
      rw [Subsingleton.elim η ξ, Subsingleton.elim ω ξ]
      simp
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨ζ, _, hζ⟩ := exists_trackingComparison ξ η x ha ha'
    exact ⟨ζ, hζ⟩

lemma tracks_interp (ξ η : Tits X) (x : X) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (interp ξ η a).Tracks (fun t ↦ interp (ξ.ray x t) (η.ray x t) a) := by
  obtain ⟨ζ, hζ, h⟩ := exists_trackingComparison ξ η x ha ha'
  rwa [← h.eq ha ha']

omit [CAT0 X] [CompleteSpace X] in
private lemma scale_exists (ξ : Tits X) (ha : 0 ≤ a) :
    ∃ η : Tits X, ∀ x t, η.ray x t = ξ.ray x (a*t) := by
  let f (x : X) (t : ℝ) := ξ.ray x (a * t)
  refine ⟨⟨f, fun _ {_} ht ↦ ray_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos ha ht),
    fun _ _ _ ↦ ray_dist_le .., a * dist ξ 0, mul_nonneg ha dist_nonneg, ?_⟩, fun _ _ ↦ rfl⟩
  intro x s t hs ht
  dsimp [f]
  rw [dist_ray _ _ (mul_nonneg ha hs) (mul_nonneg ha ht), ← mul_sub, abs_mul, abs_of_nonneg ha]
  ring

omit [CompleteSpace X] in
private lemma radial_exists (ξ : Tits X) (ha : 0 ≤ a) :
    ∃ η : Tits X, IsRadialPoint ξ a η ∧ ∀ x t, η.ray x t = ξ.ray x (a*t) := by
  cases isEmpty_or_nonempty X
  · rw [Subsingleton.elim ξ 0]
    exact ⟨0, ⟨by simp, by simp⟩, by simp⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨η, hη⟩ := scale_exists ξ ha
  refine ⟨η, ⟨?_, ?_⟩, hη⟩
  · have h := η.dist_ray_base x zero_le_one
    rw [one_mul, hη, mul_one, dist_ray_base _ _ ha] at h
    exact h.symm
  · refine tendsto_nhds_unique (η.tendsto_ratio ξ x x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hη, dist_ray _ _ (mul_nonneg ha ht.le) ht.le,
      show a*t - t = (a-1)*t by ring, abs_mul, abs_of_pos ht]
    field_simp

lemma interp_zero_ray (ξ : Tits X) (x : X) (t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (interp 0 ξ a).ray x t = ξ.ray x (a*t) := by
  obtain ⟨η, ⟨h0, h1⟩, hη⟩ := radial_exists ξ ha
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha')] at h1
  rw [dist_comm ξ] at h0 h1
  rw [← eq_interp ha ha' h0.le h1.le, hη]

instance : CAT0Cone (Tits X) where
  radial ξ a ha := by
    obtain ⟨η, hη, _⟩ := radial_exists ξ ha
    exact ⟨η, hη⟩
  similar ξ η a ha ha' := by
    rcases ha.eq_or_lt with rfl | ha
    · simp
    apply le_antisymm
    · apply dist_le _ (by positivity)
      intro x t ht
      rw [interp_zero_ray _ _ _ ha.le ha', interp_zero_ray _ _ _ ha.le ha',
        ← mul_assoc, mul_comm t a]
      exact dist_ray_le _ _ _ (by positivity)
    · rw [← le_div_iff₀' ha]
      apply dist_le _ (by positivity)
      intro x t ht
      have h := dist_ray_le (interp 0 ξ a) (interp 0 η a) x (div_nonneg ht.le ha.le)
      rwa [interp_zero_ray _ _ _ ha.le ha', interp_zero_ray _ _ _ ha.le ha',
        mul_div_cancel₀ _ ha.ne', div_mul_eq_mul_div, mul_div_assoc] at h

lemma dilate_ray (ξ : Tits X) (x : X) (t : ℝ) (ha : 0 ≤ a) :
    (dilate a ξ).ray x t = ξ.ray x (a*t) := by
  obtain ⟨η, hη, h⟩ := radial_exists ξ ha
  rw [← hη.eq ha, h]

lemma ray_pair_bound (ξ η : Tits X) (x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (ξ.ray x s) (η.ray x t) ≤ dist (dilate s ξ) (dilate t η) := by
  have h := dist_ray_le (dilate s ξ) (dilate t η) x zero_le_one
  rwa [dilate_ray _ _ _ hs, dilate_ray _ _ _ ht, mul_one, mul_one, one_mul] at h

end OAI.NumberTheory.Langlands.Tits
