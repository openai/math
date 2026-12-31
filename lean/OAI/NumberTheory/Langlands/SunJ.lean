module

public import OAI.NumberTheory.Langlands.EN.Sun
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The solar pairing

Contractivity of the direction map; four-point inequality of the solar
pairing (`Wv:gates:cross`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology

namespace Tits

variable {X : Type*} [MetricSpace X] [Zero X] {t : ℝ}

lemma tendsto_neg_busemann (ξ : Tits X) (x : X) :
    Tendsto (fun t => pairing (ξ.ray 0 t) x / t) atTop (𝓝 (-ξ.busemann 0 x)) := by
  have ha : Tendsto (fun t : ℝ => dist x 0 ^ 2 / 2 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [← zero_sub]
  refine (ha.sub (ξ.tendsto_Q 0 x)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [pairing, ξ.dist_ray_base 0 ht.le, Q, dist_comm x (ξ.ray ..)]
  ring

lemma pairing_ray_upper (ξ : Tits X) (x : X) (ht : 0 < t) :
    pairing (ξ.ray 0 t) x - -t * ξ.busemann 0 x ≤ dist x 0 ^ 2 / 2 := by
  have h := ξ.busemann_le_Q 0 x ht
  rw [Q, le_div_iff₀ (by positivity), dist_comm x] at h
  rw [pairing, ξ.dist_ray_base 0 ht.le]
  linear_combination h/2

lemma pairing_ray_lower [CAT0 X] (ξ : Tits X) (x : X) (ht : 0 ≤ t) :
    -t * ξ.busemann 0 x ≤ pairing (ξ.ray 0 t) x := by
  have h := ξ.dist_ray_sq_le 0 x ht
  rw [dist_comm 0] at h
  rw [pairing, ξ.dist_ray_base 0 ht]
  linear_combination h/2

end Tits

namespace EN

variable {X Y : Type} [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]

lemma pairing_of_dist_sq (f : X → Y) (c : ℝ) (h0 : f 0 = 0)
    (hd : ∀ a b, dist (f a) (f b) ^ 2 = c * dist a b ^ 2) (x y : X) :
    pairing (f x) (f y) = c * pairing x y := by
  rw [pairing, ← h0, hd, hd, hd, pairing]
  ring

namespace SunMap

open Langlands

variable [CAT0Cone X] [CAT0 Y] [CompleteSpace Y] (R : SunMap X Y)

lemma dir_ray (x : X) (t : ℝ) : (R.dir x).ray 0 t = R (dilate t x) := by
  rcases le_total 0 t with ht|ht
  · have hf : IsGeoRay (fun t => R (dilate t x)) :=
      .of_dist _ (fun _ _ => R.dist_map_dilate_dilate x)
    unfold dir
    refine Classical.epsilon_spec
      (p := fun ξ : Tits Y => ∀ t, 0 ≤ t → ξ.ray 0 t = R (dilate t x)) ?_ t ht
    exact ⟨_, fun t ht => by simpa only [zero_dilate, map_zero] using hf.titsEnd_ray ht⟩
  · rw [Tits.ray_nonpos _ _ ht, ← dilate_clamp, max_eq_right ht, zero_dilate, map_zero]

lemma dir_one (x : X) : (R.dir x).ray 0 1 = R x := by rw [dir_ray, one_dilate]

@[simp] lemma dir_speed (x : X) : dist (R.dir x) 0 = dist x 0 := by
  simpa only [dir_one, norm, one_mul] using ((R.dir x).dist_ray_base 0 zero_le_one).symm

@[simp] lemma dir_zero : R.dir 0 = 0 := by rw [← dist_eq_zero, dir_speed, dist_self]

lemma dist_dir_le (x y : X) : dist (R.dir x) (R.dir y) ≤ dist x y := by
  apply le_of_tendsto ((R.dir x).tendsto_ratio (R.dir y) 0 0)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [dir_ray, dir_ray, div_le_iff₀ ht, mul_comm, ← dist_dilate _ _ ht.le]
  exact R.dist_le _ _

/-- The direction map is itself a SunMap. -/
def toTits : SunMap X (Tits Y) :=
  ⟨R.dir, R.dir_speed, R.dist_dir_le⟩

lemma pairing_le_dir (x y : X) : pairing x y ≤ pairing (R.dir x) (R.dir y) :=
  R.toTits.pairing_le x y

lemma dir_dilate (x : X) (c : ℝ) : R.dir (dilate c x) = dilate c (R.dir x) :=
  R.toTits.map_dilate x c

@[fun_prop] lemma continuous_dir : Continuous R.dir := R.toTits.continuous

lemma tendsto_J (x : X) (y : Y) :
    Tendsto (fun t => pairing (R (dilate t x)) y / t) atTop (𝓝 (R.J x y)) := by
  simpa only [J, dir_ray] using (R.dir x).tendsto_neg_busemann y

lemma J_le_pairing (x : X) (y : Y) : R.J x y ≤ pairing (R x) y := by
  simpa [J, dir_one] using (R.dir x).pairing_ray_lower y zero_le_one

omit [CAT0Cone X] [CAT0 Y] [CompleteSpace Y] in
@[simp] lemma J_zero_right (x : X) : R.J x 0 = 0 := by simp [J]

@[simp] lemma J_zero_left (y : Y) : R.J 0 y = 0 := by simp [J]

lemma J_cross (x x' : X) (y y' : Y) :
    |R.J x y - R.J x y' - (R.J x' y - R.J x' y')| ≤ dist x x' * dist y y' := by
  unfold J
  rw [neg_sub_neg, neg_sub_neg, Tits.busemann_sub, Tits.busemann_sub, mul_comm]
  exact ((R.dir x).abs_busemann_sub _ y y').trans
    (mul_le_mul_of_nonneg_left (R.dist_dir_le ..) dist_nonneg)

lemma abs_J_sub_left (x x' : X) (y : Y) :
    |R.J x y - R.J x' y| ≤ dist x x' * dist y 0 := by simpa using R.J_cross x x' y 0

lemma abs_J_sub_right (x : X) (y y' : Y) :
    |R.J x y - R.J x y'| ≤ dist x 0 * dist y y' := by simpa using R.J_cross x 0 y y'

lemma abs_J (x : X) (y : Y) : |R.J x y| ≤ dist x 0 * dist y 0 := by
  simpa using R.abs_J_sub_right x y 0

lemma tendsto_J_both {ι : Type*} {l : Filter ι}
    {x : ι → X} {x₀ : X} {y : ι → Y} {y₀ : Y}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i => R.J (x i) (y i)) l (𝓝 (R.J x₀ y₀)) := by
  unfold J
  apply Tendsto.neg
  apply Filter.Tendsto.busemann _ tendsto_const_nhds hy
  exact (R.continuous_dir.tendsto x₀).comp hx

@[fun_prop] lemma continuous_J {T : Type*} [TopologicalSpace T] {x : T → X} {y : T → Y}
    (hx : Continuous x) (hy : Continuous y) :
    Continuous fun t => R.J (x t) (y t) :=
  continuous_iff_continuousAt.mpr fun t =>
    (((R.continuous_dir.comp hx).tendsto t).busemann tendsto_const_nhds (hy.tendsto t)).neg

lemma J_dilate (x : X) (y : Y) {c : ℝ} (hc : 0 ≤ c) :
    R.J (dilate c x) y = c * R.J x y := by
  rw [J, dir_dilate, Tits.dilate_busemann _ _ _ hc, ← mul_neg, J]

omit [CAT0Cone X] [CompleteSpace Y] in
lemma J_interp_right (x : X) (y y' : Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t) * R.J x y + t * R.J x y' ≤ R.J x (interp y y' t) := by
  unfold J
  linear_combination (R.dir x).busemann_interp_le 0 y y' ht ht'

omit [CAT0Cone X] in
lemma J_ray (x : X) (y : Y) (ξ : Tits Y) {t : ℝ} (ht : 0 ≤ t) :
    R.J x y + t * pairing (R.dir x) ξ ≤ R.J x (ξ.ray y t) := by
  rw [J, J, ← Tits.busemann_add _ 0 y (ξ.ray ..)]
  linear_combination (R.dir x).busemann_ray_le ξ y ht

lemma J_dir_ray (x x' : X) (y : Y) {t : ℝ} (ht : 0 ≤ t) :
    R.J x y + t * pairing x x' ≤ R.J x ((R.dir x').ray y t) :=
  le_trans (by gcongr; exact R.pairing_le_dir ..) (R.J_ray x y _ ht)

lemma pairing_le_J_map (x x' : X) : pairing x x' ≤ R.J x (R x') := by
  simpa [dir_one] using R.J_dir_ray x x' 0 zero_le_one

@[simp] lemma J_map_self (x : X) : R.J x (R x) = dist x 0 ^ 2 :=
  le_antisymm ((R.J_le_pairing x _).trans_eq (by rw [pairing_self, R.norm]))
    ((pairing_self x).symm.le.trans (R.pairing_le_J_map x x))

lemma J_of_dist_sq {X' Y' : Type} [MetricSpace X'] [Zero X'] [CAT0Cone X']
    [MetricSpace Y'] [Zero Y'] [CAT0 Y'] [CompleteSpace Y'] (R' : SunMap X' Y')
    (f : X → X') (g : Y → Y') (c : ℝ)
    (hf0 : f 0 = 0) (hf : ∀ a b, dist (f a) (f b) ^ 2 = c * dist a b ^ 2)
    (hg : ∀ a b, dist (g a) (g b) ^ 2 = c * dist a b ^ 2)
    (he : ∀ x, R' (f x) = g (R x)) (x : X) (y : Y) :
    R'.J (f x) (g y) = c * R.J x y := by
  have hg0 : g 0 = 0 := by rw [← R.map_zero, ← he, hf0, R'.map_zero]
  apply tendsto_nhds_unique (R'.tendsto_J ..)
  refine ((R.tendsto_J x y).const_mul c).congr fun t => ?_
  rw [← dilate_of_dist_sq f c hf0 hf, he, pairing_of_dist_sq g c hg0 hg, mul_div_assoc]

lemma J_comp_ge {Z : Type} [MetricSpace Z] [Zero Z] [CAT0 Z] [CompleteSpace Z]
    (S : SunMap Y Z) (x : X) (y : Y) :
    R.J x y ≤ (S.comp R).J x (S y) := by
  refine le_of_tendsto_of_tendsto (R.tendsto_J ..) ((S.comp R).tendsto_J ..) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact div_le_div_of_nonneg_right (S.pairing_le ..) ht.le

omit [CAT0 Y] in
lemma J_eq_pairing [CAT0Cone Y] (x : X) (y : Y) :
    R.J x y = pairing (R x) y := by
  apply tendsto_nhds_unique (R.tendsto_J ..)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [R.map_dilate, pairing_dilate _ _ ht.le, mul_div_cancel_left₀ _ ht.ne']

@[simp] lemma J_id [CompleteSpace X] (x y : X) : (id X).J x y = pairing x y :=
  (id X).J_eq_pairing x y

end SunMap
end EN
end OAI.NumberTheory.Langlands
