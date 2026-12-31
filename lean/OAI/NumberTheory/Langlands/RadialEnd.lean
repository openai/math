module

public import OAI.NumberTheory.Langlands.CAT0Basic
public import OAI.NumberTheory.Langlands.IsGeoLine.LineInfinity
import OAI.NumberTheory.Langlands.ConeLine
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic

/-!
# The boundary of a cone

`radialEnd` identifies a CAT(0) cone isometrically with its Tits cone.
No completeness needed for this. Translation, Busemann and line parallel sets
agree with the cone formulas.
-/

@[expose] public section

noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands

open Langlands

variable {X : Type*} [MetricSpace X] [Zero X]

def radialEnd (x : X) : Tits X := titsEnd (fun t ↦ dilate t x)

variable [CAT0Cone X] {t : ℝ}

lemma radialEnd_ray (x p : X) (t : ℝ) :
    (radialEnd x).ray p t = coneAdd p (dilate t x) := by
  let ξ : Tits X := {
    ray p t := coneAdd p (dilate t x)
    ray_nonpos p t ht := by
      rw [← dilate_clamp, max_eq_right ht, zero_dilate, coneAdd_zero]
    ray_dist_le p q t := by
      simpa only [dist_self, add_zero] using dist_coneAdd_le p (dilate t x) q (dilate t x)
    exists_speed := ⟨dist x 0, dist_nonneg, fun p _ _ hs ht ↦ dist_coneAdd_flow p x hs ht⟩
  }
  have h (t : ℝ) : ξ.ray (dilate 0 x) t = dilate t x := by simp [ξ]
  have he : radialEnd x = ξ := by
    have he : ∃ η : Tits X, ∀ t, 0 ≤ t → η.ray (dilate 0 x) t = dilate t x :=
      ⟨ξ, fun t _ ↦ h t⟩
    apply Tits.unique (dilate 0 x)
    intro t ht
    rw [h]
    exact Classical.epsilon_spec he t ht
  rw [he]

lemma radialEnd_ray_zero (x : X) (t : ℝ) : (radialEnd x).ray 0 t = dilate t x := by
  rw [radialEnd_ray, coneAdd_zero_left]

@[simp] lemma radialEnd_base (x : X) : (radialEnd x).ray 0 1 = x := by
  rw [radialEnd_ray_zero, one_dilate]

@[simp] lemma radialEnd_back (ξ : Tits X) : radialEnd (ξ.ray 0 1) = ξ := by
  refine Tits.unique 0 fun t ht ↦ ?_
  rw [radialEnd_ray_zero]
  symm
  apply IsRadialPoint.eq _ ht
  constructor
  · rw [Tits.dist_ray_base _ _ ht, Tits.dist_ray_base _ _ zero_le_one, one_mul]
  · rw [Tits.dist_ray _ _ ht zero_le_one, Tits.dist_ray_base _ _ zero_le_one, one_mul]

lemma Tits.ray_to_base (ξ : Tits X) (x : X) (t : ℝ) :
    ξ.ray x t = coneAdd x (dilate t (ξ.ray 0 1)) := by
  simpa only [radialEnd_back] using radialEnd_ray (ξ.ray 0 1) x t

@[simp] lemma radialEnd_zero : radialEnd (0 : X) = 0 :=
  radialEnd_back 0

@[simp] lemma dist_radialEnd (x y : X) : dist (radialEnd x) (radialEnd y) = dist x y := by
  refine tendsto_nhds_unique (Tits.tendsto_ratio _ _ 0 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [radialEnd_ray_zero, radialEnd_ray_zero, dist_dilate _ _ ht.le,
    mul_div_cancel_left₀ _ ht.ne']

lemma isometry_radialEnd : Isometry (radialEnd (X := X)) :=
  Isometry.of_dist_eq dist_radialEnd

@[simp] lemma radialEnd_speed (x : X) : dist (radialEnd x) 0 = dist x 0 := by
  rw [← radialEnd_zero, dist_radialEnd]

@[simp] lemma pairing_radialEnd (x y : X) : pairing (radialEnd x) (radialEnd y) = pairing x y := by
  simp [pairing]

lemma radialEnd_busemann_zero (x y : X) : (radialEnd x).busemann 0 y = -pairing y x := by
  have h : Tendsto (fun t : ℝ ↦ dist y 0 ^ 2 / 2 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h' := h.sub_const (pairing y x)
  rw [zero_sub] at h'
  refine tendsto_nhds_unique (Tits.tendsto_Q ..) (h'.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Tits.Q, radialEnd_ray_zero, radialEnd_speed, dist_sq_eq y (dilate t x),
    dist_dilate_zero _ ht.le, pairing_dilate_right _ _ ht.le]
  field_simp
  ring

lemma radialEnd_busemann (x p q : X) :
    (radialEnd x).busemann p q = pairing p x - pairing q x := by
  rw [← Tits.busemann_sub _ 0, radialEnd_busemann_zero, radialEnd_busemann_zero]
  ring

lemma Tits.busemann_to_base (ξ : Tits X) (p q : X) :
    ξ.busemann p q = pairing p (ξ.ray 0 1) - pairing q (ξ.ray 0 1) := by
  simpa only [radialEnd_back] using radialEnd_busemann (ξ.ray 0 1) p q

lemma slide_to_base (f : ℝ → X) (x : X) (t : ℝ) :
    slide f x t = coneAdd x (coneLine ((titsEnd f).ray 0 1) ((titsBack f).ray 0 1) t) := by
  unfold slide coneLine
  split <;> rw [Tits.ray_to_base]

lemma ConeOpposite.line {u v : X} (h : ConeOpposite u v) : IsGeoLine (coneLine u v) :=
  IsGeoLine.of_dist _ (h.dist_line_line)

variable [CompleteSpace X]

lemma radialEnd_interp (x y : X) (t : ℝ) :
    radialEnd (interp x y t) = interp (radialEnd x) (radialEnd y) t :=
  isometry_radialEnd.interp x y t

lemma radialEnd_dilate (x : X) (t : ℝ) : radialEnd (dilate t x) = dilate t (radialEnd x) := by
  rw [← dilate_clamp, ← dilate_clamp t (radialEnd x)]
  let ht := le_max_right t 0
  apply IsRadialPoint.eq _ ht
  constructor
  · rw [radialEnd_speed, radialEnd_speed, dist_dilate_zero _ ht]
  · rw [dist_radialEnd, radialEnd_speed, dist_dilate_self _ ht]

lemma radialEnd_coneAdd (x y : X) :
    radialEnd (coneAdd x y) = coneAdd (radialEnd x) (radialEnd y) := by
  rw [coneAdd, coneAdd, radialEnd_dilate, radialEnd_interp]

lemma radialEnd_opposite {u v : X} :
    ConeOpposite (radialEnd u) (radialEnd v) ↔ ConeOpposite u v := by
  rw [ConeOpposite, ← radialEnd_coneAdd, ← radialEnd_zero, isometry_radialEnd.injective.eq_iff]
  rfl

namespace IsGeoLine

variable {f : ℝ → X}

lemma opposite_base (hf : IsGeoLine f) :
    ConeOpposite ((titsEnd f).ray 0 1) ((titsBack f).ray 0 1) := by
  rw [← radialEnd_opposite, radialEnd_back, radialEnd_back]
  exact hf.opposite

lemma parallel_zero (hf : IsGeoLine f) : GeoParallel f 0 := by
  apply hf.parallel_of_le
  rw [Tits.busemann_to_base, Tits.busemann_to_base, zero_pairing, zero_pairing, sub_zero, sub_zero]
  exact hf.opposite_base.sum_le _

lemma parallel_base (hf : IsGeoLine f) {x : X} : GeoParallel f x ↔
    ConeParallel ((titsEnd f).ray 0 1) ((titsBack f).ray 0 1) x := by
  have h := hf.parallel_zero
  rw [GeoParallel, Tits.busemann_to_base, Tits.busemann_to_base] at h ⊢
  rw [zero_pairing, zero_pairing] at h
  exact ⟨fun hx ↦ ⟨hf.opposite_base, by linarith⟩, fun hx ↦ by linarith [hx.eq]⟩

lemma isGeoCone (hf : IsGeoLine f) : IsGeoCone {x | GeoParallel f x} := by
  simp_rw [hf.parallel_base]
  exact hf.opposite_base.parallel_cone

lemma ends_eq (hf : IsGeoLine f) (h : f 0 = 0) :
    titsEnd f = radialEnd (f 1) ∧ titsBack f = radialEnd (f (-1)) := by
  have h₁ := hf.end_ray 0 zero_le_one
  have h₂ := hf.back_ray 0 zero_le_one
  rw [h, zero_add] at h₁
  rw [h, zero_sub] at h₂
  rw [← h₁, ← h₂, radialEnd_back, radialEnd_back]
  exact ⟨rfl, rfl⟩

lemma coneOpposite (hf : IsGeoLine f) (h : f 0 = 0) :
    ConeOpposite (f 1) (f (-1)) := by
  rw [← radialEnd_opposite, ← (hf.ends_eq h).1, ← (hf.ends_eq h).2]
  exact hf.opposite

lemma parallel_cone (hf : IsGeoLine f) (h : f 0 = 0) {x : X} :
    GeoParallel f x ↔ ConeParallel (f 1) (f (-1)) x := by
  rw [hf.parallel_base, (hf.ends_eq h).1, (hf.ends_eq h).2, radialEnd_base, radialEnd_base]

lemma coneLine_eq (hf : IsGeoLine f) (h : f 0 = 0) (t : ℝ) :
    coneLine (f 1) (f (-1)) t = f t := by
  have he := hf.slide_line 0 t
  rwa [slide_to_base, h, coneAdd_zero_left, (hf.ends_eq h).1, (hf.ends_eq h).2,
    radialEnd_base, radialEnd_base, zero_add] at he

lemma slide_coneAdd (hf : IsGeoLine f) (h : f 0 = 0) (x : X) (t : ℝ) :
    slide f x t = coneAdd x (f t) := by
  rw [slide_to_base, (hf.ends_eq h).1, (hf.ends_eq h).2,
    radialEnd_base, radialEnd_base, hf.coneLine_eq h]

end IsGeoLine

lemma ConeOpposite.parallel_line_iff {u v x : X} (h : ConeOpposite u v) :
    GeoParallel (coneLine u v) x ↔ ConeParallel u v x := by
  rw [h.line.parallel_cone (coneLine_zero ..), coneLine_one, coneLine_neg, coneLine_one]

end OAI.NumberTheory.Langlands
