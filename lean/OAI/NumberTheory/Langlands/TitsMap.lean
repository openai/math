module

public import OAI.NumberTheory.Langlands.CAT0Line
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Functoriality of rays

Busemann contraction under a Lipschitz map optimal on a ray, quantitative commute
estimate; maps of parallel sets; boundary embedding of an isometry.
-/

@[expose] public section

noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {ξ : Tits X} {η : Tits Y} {F : X → Y} {o : X} {K t : ℝ}

namespace Tits

/-- Lipschitz map optimal on a particular ray. -/
structure Optimal (F : X → Y) (K : ℝ) (o : X) (ξ : Tits X) (η : Tits Y) : Prop where
  dist_le (x y : X) : dist (F x) (F y) ≤ K * dist x y
  speed : dist η 0 = K * dist ξ 0
  ray {t : ℝ} (ht : 0 ≤ t) : F (ξ.ray o t) = η.ray (F o) t

lemma Optimal.busemann_le (h : Optimal F K o ξ η) (x : X) :
    η.busemann (F o) (F x) ≤ K ^ 2 * ξ.busemann o x := by
  refine le_of_tendsto_of_tendsto (tendsto_dist_sub ..)
    ((ξ.tendsto_dist_sub o x).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← h.ray ht]
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_right (h.dist_le _ _) _) dist_nonneg).trans ?_
  rw [h.speed]
  exact le_of_eq (by ring)

lemma Optimal.commute_sq [CAT0 X] [CAT0 Y] (h : Optimal F K o ξ η) (x : X) (ht : 0 ≤ t) :
    dist (η.ray (F x) t) (F (ξ.ray x t)) ^ 2 ≤
      2 * t * (K ^ 2 * ξ.busemann o x - η.busemann (F o) (F x)) := by
  refine (η.dist_ray_sq_le (F x) _ ht).trans ?_
  have hd := pow_le_pow_left₀ dist_nonneg (h.dist_le x (ξ.ray x t)) 2
  have hb := h.busemann_le (ξ.ray x t)
  rw [dist_comm x, ξ.dist_ray_base _ ht] at hd
  rw [ξ.busemann_ray' _ _ ht] at hb
  rw [← η.busemann_sub (F o) (F x), h.speed]
  linarith [mul_le_mul_of_nonneg_left hb ht]

lemma Optimal.commute [CAT0 X] [CAT0 Y] (h : Optimal F K o ξ η)
    {x : X} (hx : η.busemann (F o) (F x) = K ^ 2 * ξ.busemann o x) (t : ℝ) :
    F (ξ.ray x t) = η.ray (F x) t := by
  rcases le_total t 0 with ht | ht
  · rw [ray_nonpos _ _ ht, ray_nonpos _ _ ht]
  have hb := h.commute_sq x ht
  rw [hx, sub_self, mul_zero] at hb
  rw [eq_comm, ← dist_le_zero]
  exact le_of_sq_le_sq (by simpa using hb) le_rfl

end Tits

section Line

variable [CAT0 X] [CAT0 Y] [CompleteSpace X] [CompleteSpace Y] {f : ℝ → X} {g : ℝ → Y}

lemma IsGeoLine.map_parallel (hf : IsGeoLine f) (hg : IsGeoLine g)
    (hF : ∀ x y, dist (F x) (F y) ≤ K * dist x y)
    (hd : dist (g 1) (g 0) = K * dist (f 1) (f 0))
    (hm : ∀ t, F (f t) = g t) {x : X} (hx : GeoParallel f x) :
    GeoParallel g (F x) ∧
      (titsEnd g).busemann (g 0) (F x) = K ^ 2 * (titsEnd f).busemann (f 0) x ∧
      ∀ t, F (slide f x t) = slide g (F x) t := by
  have hp : Tits.Optimal F K (f 0) (titsEnd f) (titsEnd g) := {
    dist_le := hF
    speed := by rw [hg.end_speed, hf.end_speed, hd]
    ray := fun ht ↦ by rw [hm 0, hf.end_ray _ ht, hg.end_ray _ ht, hm] }
  have hn : Tits.Optimal F K (f 0) (titsBack f) (titsBack g) := {
    dist_le := hF
    speed := by rw [hg.back_speed, hf.back_speed, hd]
    ray := fun ht ↦ by rw [hm 0, hf.back_ray _ ht, hg.back_ray _ ht, hm] }
  have h1 := hp.busemann_le x
  have h2 := hn.busemann_le x
  have h3 := hg.sum_nonneg (F x)
  unfold GeoParallel at *
  rw [← hm 0] at h3 ⊢
  have h4 := congrArg (fun a ↦ K ^ 2 * a) hx
  refine ⟨by linarith, by linarith, ?_⟩
  intro t
  unfold slide
  split
  · exact hp.commute (by linarith) t
  · exact hn.commute (by linarith) _

end Line

lemma IsGeoRay.isometry {f : ℝ → X} (hf : IsGeoRay f) (hF : Isometry F) :
    IsGeoRay (F ∘ f) := by
  intro s t hs ht
  simp only [Function.comp_apply, hF.dist_eq, hf hs ht]

lemma IsGeoLine.isometry {f : ℝ → X} (hf : IsGeoLine f) (hF : Isometry F) :
    IsGeoLine (F ∘ f) := by
  intro s t
  simp only [Function.comp_apply, hF.dist_eq, hf s t]

/-- Map on the boundary induced by an isometry. -/
def titsMap (F : X → Y) (ξ : Tits X) : Tits Y :=
  Classical.epsilon fun η ↦ dist η 0 = dist ξ 0 ∧ ∀ x t, η.ray (F x) t = F (ξ.ray x t)

variable [CAT0 Y] [CompleteSpace Y]

lemma titsMap_spec (hF : Isometry F) (ξ : Tits X) :
    dist (titsMap F ξ) 0 = dist ξ 0 ∧ ∀ x t, (titsMap F ξ).ray (F x) t = F (ξ.ray x t) := by
  apply Classical.epsilon_spec (p := fun η : Tits Y ↦ dist η 0 = dist ξ 0 ∧
    ∀ x t, η.ray (F x) t = F (ξ.ray x t))
  cases isEmpty_or_nonempty X
  · have h : ξ = 0 := by ext x; exact isEmptyElim x
    exact ⟨0, by simp [h], fun x ↦ isEmptyElim x⟩
  obtain ⟨o⟩ := ‹Nonempty X›
  have ho := (ξ.isGeoRay o).isometry hF
  let η := titsEnd (F ∘ ξ.ray o)
  have he (t : ℝ) (ht : 0 ≤ t) : η.ray (F o) t = F (ξ.ray o t) := by
    simpa only [Function.comp_apply, Tits.ray_zero] using ho.titsEnd_ray ht
  refine ⟨η, ?_, fun x t ↦ ?_⟩
  · simpa only [Function.comp_apply, Tits.ray_zero, hF.dist_eq,
      Tits.dist_ray_base _ _ zero_le_one, one_mul] using ho.speed
  · rcases le_total t 0 with ht | ht
    · rw [Tits.ray_nonpos _ _ ht, Tits.ray_nonpos _ _ ht]
    have hx := (ξ.isGeoRay x).isometry hF
    have hb : ∀ᶠ t in atTop, dist ((F ∘ ξ.ray x) t) (η.ray (F o) t) ≤ dist x o := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [he _ ht, Function.comp_apply, hF.dist_eq]
      exact ξ.ray_dist_le ..
    simpa only [Function.comp_apply, Tits.ray_zero] using
      (hx.asymptotic_bounded η (F o) _ hb ht).symm

lemma titsMap_speed (hF : Isometry F) (ξ : Tits X) :
    dist (titsMap F ξ) 0 = dist ξ 0 := (titsMap_spec hF ξ).1

lemma titsMap_ray (hF : Isometry F) (ξ : Tits X) (x : X) (t : ℝ) :
    (titsMap F ξ).ray (F x) t = F (ξ.ray x t) := (titsMap_spec hF ξ).2 x t

lemma titsMap_zero (hF : Isometry F) : titsMap F 0 = 0 :=
  dist_eq_zero.mp (by rw [titsMap_speed hF, dist_self])

lemma titsMap_busemann (hF : Isometry F) (ξ : Tits X) (x y : X) :
    (titsMap F ξ).busemann (F x) (F y) = ξ.busemann x y := by
  refine tendsto_nhds_unique (Tits.tendsto_dist_sub ..)
    ((ξ.tendsto_dist_sub x y).congr fun t ↦ ?_)
  rw [titsMap_ray hF, hF.dist_eq, titsMap_speed hF]

variable [CAT0 X]

lemma isometry_titsMap (hF : Isometry F) : Isometry (titsMap F) := by
  apply Isometry.of_dist_eq
  intro ξ η
  cases isEmpty_or_nonempty X
  · have h : ξ = η := by ext x; exact isEmptyElim x
    rw [h, dist_self, dist_self]
  obtain ⟨x⟩ := ‹Nonempty X›
  refine tendsto_nhds_unique (Tits.tendsto_ratio _ _ (F x) (F x))
    ((ξ.tendsto_ratio η x x).congr fun t ↦ ?_)
  rw [titsMap_ray hF, titsMap_ray hF, hF.dist_eq]

variable [CompleteSpace X] {f : ℝ → X}

lemma titsEnd_isometry (hf : IsGeoRay f) (hF : Isometry F) :
    titsEnd (F ∘ f) = titsMap F (titsEnd f) := by
  refine Tits.unique (F (f 0)) fun t ht ↦ ?_
  rw [titsMap_ray hF, hf.titsEnd_ray ht]
  exact (hf.isometry hF).titsEnd_ray ht

lemma titsBack_isometry (hf : IsGeoLine f) (hF : Isometry F) :
    titsBack (F ∘ f) = titsMap F (titsBack f) :=
  titsEnd_isometry hf.rev.ray hF

lemma geoParallel_isometry (hf : IsGeoLine f) (hF : Isometry F) (x : X) :
    GeoParallel (F ∘ f) (F x) ↔ GeoParallel f x := by
  unfold GeoParallel
  rw [titsEnd_isometry hf.ray hF, titsBack_isometry hf hF, Function.comp_apply,
    titsMap_busemann hF, titsMap_busemann hF]

lemma slide_isometry (hf : IsGeoLine f) (hF : Isometry F) (x : X) (t : ℝ) :
    slide (F ∘ f) (F x) t = F (slide f x t) := by
  unfold slide
  rw [titsEnd_isometry hf.ray hF, titsBack_isometry hf hF, titsMap_ray hF, titsMap_ray hF]
  split <;> rfl

end OAI.NumberTheory.Langlands
