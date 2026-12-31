module

public import OAI.NumberTheory.Langlands.CAT0Line
public import OAI.NumberTheory.Langlands.Tits.BusemannPairing
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.ConeLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Directions parallel with a line
-/

public section

open Filter Set Topology
namespace OAI.NumberTheory.Langlands.IsGeoLine

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]
  {f : ℝ → X} {ξ : Tits X} {x : X} {t : ℝ}

lemma opposite (hf : IsGeoLine f) :
    ConeOpposite (titsEnd f) (titsBack f) := by
  refine ConeOpposite.of_dist_eq (by rw [hf.end_speed, hf.back_speed]) ?_
  refine tendsto_nhds_unique (Tits.tendsto_ratio _ _ (f 0) (f 0)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hf.end_speed, hf.end_ray _ ht.le, hf.back_ray _ ht.le, hf (0+t), eq_div_iff ht.ne',
    abs_of_nonneg (by linarith)]
  ring

lemma coneParallel_of_ray (hf : IsGeoLine f) (hx : GeoParallel f x)
    (h : ∀ t : ℝ, 0 ≤ t → GeoParallel f (ξ.ray x t)) :
    ConeParallel (titsEnd f) (titsBack f) ξ := by
  have h0 : -pairing (titsEnd f) ξ + -pairing (titsBack f) ξ = 0 := by
    refine tendsto_nhds_unique ((Tits.tendsto_pairing _ _ x).add (Tits.tendsto_pairing _ _ x))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← add_div, hx.inc (h t ht), zero_div]
  refine ⟨hf.opposite, ?_⟩
  rw [pairing_comm ξ, pairing_comm ξ]
  linarith

lemma parallel_ray_base (hf : IsGeoLine f)
    (hξ : ConeParallel (titsEnd f) (titsBack f) ξ)
    (hx : GeoParallel f x) (ht : 0 ≤ t) :
    GeoParallel f (ξ.ray x t) ∧
      (titsEnd f).busemann x (ξ.ray x t) = -t * pairing ξ (titsEnd f) := by
  have h₁ := (titsEnd f).busemann_ray_le ξ x ht
  have h₂ := (titsBack f).busemann_ray_le ξ x ht
  rw [pairing_comm] at h₁ h₂
  rw [hξ.pairing_right] at h₂
  have h₃ := hf.sum_nonneg (ξ.ray x t)
  unfold GeoParallel at *
  rw [← (titsEnd f).busemann_add (f 0) x, ← (titsBack f).busemann_add (f 0) x] at h₃ ⊢
  constructor <;> linarith

lemma parallel_ray (hf : IsGeoLine f)
    (hξ : ConeParallel (titsEnd f) (titsBack f) ξ)
    (hx : GeoParallel f x) (t : ℝ) :
    GeoParallel f (ξ.ray x t) := by
  rcases le_total 0 t with ht | ht
  · exact (hf.parallel_ray_base hξ hx ht).1
  rwa [Tits.ray_nonpos _ _ ht]

lemma parallel_busemann_slide_le
    (hξ : ConeParallel (titsEnd f) (titsBack f) ξ) (x : X) (t : ℝ) :
    ξ.busemann x (slide f x t) ≤ -t * pairing ξ (titsEnd f) := by
  unfold slide
  split
  · exact ξ.busemann_ray_le _ _ ‹_›
  next ht =>
    refine (ξ.busemann_ray_le _ _ (by linarith)).trans ?_
    rw [hξ.pairing_right]
    exact le_of_eq (by ring)

lemma parallel_busemann_slide (hf : IsGeoLine f)
    (hξ : ConeParallel (titsEnd f) (titsBack f) ξ)
    (hx : GeoParallel f x) (t : ℝ) :
    ξ.busemann x (slide f x t) = -t * pairing ξ (titsEnd f) := by
  refine (parallel_busemann_slide_le hξ x t).antisymm ?_
  have h := parallel_busemann_slide_le hξ (slide f x t) (-t)
  rw [hf.slide_cancel hx, Tits.busemann_comm] at h
  linarith

lemma ray_slide (hf : IsGeoLine f)
    (hξ : ConeParallel (titsEnd f) (titsBack f) ξ)
    (hx : GeoParallel f x) (s t : ℝ) :
    ξ.ray (slide f x s) t = slide f (ξ.ray x t) s := by
  rcases le_total t 0 with ht | ht
  · rw [Tits.ray_nonpos _ _ ht, Tits.ray_nonpos _ _ ht]
  have hy := hf.parallel_ray hξ hx t
  symm
  apply ξ.eq_ray _ _ ht
  · rw [hf.dist_slide hx hy, dist_comm, ξ.dist_ray_base _ ht]
  · rw [← ξ.busemann_sub x, ← ξ.busemann_add x (ξ.ray x t),
      hf.parallel_busemann_slide hξ hx, hf.parallel_busemann_slide hξ hy,
      ξ.busemann_ray _ ht, add_sub_cancel_right]

lemma add_line_ray (hf : IsGeoLine f)
    (hξ : ConeParallel (titsEnd f) (titsBack f) ξ)
    (hx : GeoParallel f x) (s : ℝ) (ht : 0 ≤ t) :
    (coneAdd ξ (coneLine (titsEnd f) (titsBack f) s)).ray x t =
      slide f (ξ.ray x t) (s * t) := by
  let η := coneAdd ξ (coneLine (titsEnd f) (titsBack f) s)
  have hp : pairing η (titsEnd f) =
      pairing ξ (titsEnd f) + s * pairing (titsEnd f) (titsEnd f) :=
    hξ.pairing_add_line hξ.opp.parallel_left s
  have hd : dist ξ η ^ 2 = s ^ 2 * dist (titsEnd f) 0 ^ 2 := by
    simpa [η] using hξ.dist_add_line_sq hξ 0 s
  have he : ConeParallel (titsEnd f) (titsBack f) η := hξ.add_line s
  have h := pow_le_pow_left₀ dist_nonneg (ξ.dist_ray_le η x ht) 2
  rw [mul_pow, hd] at h
  change η.ray x t = _
  symm
  rw [← dist_le_zero]
  apply le_of_sq_le_sq _ le_rfl
  rw [hf.dist_slide_sq (hf.parallel_ray hξ hx _) (hf.parallel_ray he hx _),
    ← (titsEnd f).busemann_sub x, (hf.parallel_ray_base hξ hx ht).2,
    (hf.parallel_ray_base he hx ht).2, hp, pairing_self, ← hf.end_speed]
  linarith

lemma add_line_busemann (hf : IsGeoLine f)
    (hξ : ConeParallel (titsEnd f) (titsBack f) ξ)
    (hx : GeoParallel f x) {y : X} (hy : GeoParallel f y) (s : ℝ) :
    (coneAdd ξ (coneLine (titsEnd f) (titsBack f) s)).busemann x y =
      ξ.busemann x y + s * (titsEnd f).busemann x y := by
  have he := hξ.dist_add_line_sq hξ.opp.parallel_zero s 0
  simp only [coneLine_zero, coneAdd_zero, sub_zero, zero_pairing] at he
  refine tendsto_nhds_unique (Tits.tendsto_Q ..) (((ξ.tendsto_Q x y).add_const _).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold Tits.Q
  rw [he, hf.add_line_ray hξ hx _ ht.le, dist_comm y (slide ..),
    hf.dist_slide_sq (hf.parallel_ray hξ hx _) hy, ← hf.end_speed,
    ← (titsEnd f).busemann_sub x (ξ.ray x t), (hf.parallel_ray_base hξ hx ht.le).2,
    dist_comm y]
  field_simp
  ring

end OAI.NumberTheory.Langlands.IsGeoLine
