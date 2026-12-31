module

public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam
public import OAI.NumberTheory.Langlands.RayDefs
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Direction of a beam

A beam starts at zero, with timing and velocity normalized as induced from
the physical construction. The direction is *not* normalized to unit speed:
`dist x.dir 0 ^ 2 = x.variance`.

Tensor, assembly, scaling, and taking rate all transport the ray operations.
The formulas work from arbitrary probes, not necessarily bounded probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.RayBeam

open EN Real _root_.Filter

variable {X : Type*} [MetricSpace X] [Zero X] (x : RayBeam X)

def dir : Tits X := titsEnd x.point

lemma isGeoRay : IsGeoRay x.point := by
  intro s t hs ht
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [x.ray hs ht, x.start, mul_pow, sq_abs, x.variance_eq]

variable [CAT0 X] [CompleteSpace X]

lemma dir_ray {t} (ht : 0 ≤ t) : x.dir.ray 0 t = x.point t := by
  simpa only [dir,x.start] using x.isGeoRay.titsEnd_ray ht

lemma speed : dist x.dir 0 ^ 2 = x.variance := by
  rw [dir,x.isGeoRay.speed,x.start,x.variance_eq]

lemma dist_ray_sq (b : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x.dir.ray b s) (x.dir.ray b t) ^ 2 = (s-t)^2 * x.variance := by
  rw [Tits.dist_ray _ _ hs ht, mul_pow, sq_abs, x.speed]

lemma error_le (b : X) {t : ℝ} (ht : 0 ≤ t) :
    dist (x.dir.ray b t) (x.point t) ^ 2 ≤ dist b 0 ^ 2 := by
  rw [← x.dir_ray ht]
  exact pow_le_pow_left₀ dist_nonneg (x.dir.ray_dist_le _ _ _) _

lemma ray_eq (f : ℝ → X) {b : X} {t : ℝ} (ht : 0 ≤ t) (M : ℝ) (hz : f 0 = b)
    (hg : ∀ s t, 0 ≤ s → 0 ≤ t → dist (f s) (f t)^2 = (s-t)^2 * x.variance)
    (hh : ∀ t, 0 ≤ t → dist (f t) (x.point t) ^ 2 ≤ M) :
    x.dir.ray b t = f t := by
  have hf : IsGeoRay f := by
    intro s t hs ht
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [hg s t hs ht, mul_pow, sq_abs, hg 1 0 zero_le_one le_rfl]
    simp
  rw [← hz]
  symm
  apply hf.asymptotic_bounded _ 0 √M _ ht
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [x.dir_ray hs]
  exact le_sqrt_of_sq_le (hh s hs)

lemma dir_ray_scale (u : ℝ) (b : X) {t} (ht : 0 ≤ t) :
    (x.scale u).dir.ray b t = x.dir.ray b (|u| * t) := by
  refine ray_eq _ (fun t => x.dir.ray b (|u| * t)) ht (dist b 0 ^ 2) (by simp) ?_ ?_
  · intro i j hi hj
    rw [dist_ray_sq _ _ (by positivity) (by positivity), ← mul_sub, mul_pow, sq_abs]
    simp only [scale]; ring
  · exact fun i hi => error_le x b (by positivity)

lemma dir_ray_map {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
    (y : RayBeam Y) (f : X → Y) (hf : Isometry f)
    (h : ∀ t, 0 ≤ t → f (x.point t) = y.point t) (b : X) {t} (ht : 0 ≤ t) :
    y.dir.ray (f b) t = f (x.dir.ray b t) := by
  refine ray_eq y (fun t => f (x.dir.ray b t)) ht (dist b 0 ^ 2) (by simp) ?_ ?_
  · intro i j hi hj
    rw [hf.dist_eq, dist_ray_sq _ _ hi hj, ← x.ray hi hj, ← y.ray hi hj,
      ← h i hi, ← h j hj, hf.dist_eq]
  · intro i hi
    rw [← h i hi,hf.dist_eq]
    exact error_le x b hi

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K} {A B : Lab K}

lemma dir_ray_tens (x : RayBeam (State G A)) (y : RayBeam (State G B))
    (a : State G A) (b : State G B) {t} (ht : 0 ≤ t) :
    (x.tens y).dir.ray (a ⊗ₑ b) t = x.dir.ray a t ⊗ₑ y.dir.ray b t := by
  refine ray_eq _ (fun t => x.dir.ray a t ⊗ₑ y.dir.ray b t) ht
    (dist a 0 ^ 2 + dist b 0 ^ 2) (by simp) ?_ ?_
  · intro i j hi hj
    rw [dist_tens_sq,dist_ray_sq _ _ hi hj,dist_ray_sq _ _ hi hj, ← mul_add]
    rfl
  · intro i hi
    simp only [tens,dist_tens_sq]
    exact add_le_add (x.error_le a hi) (y.error_le b hi)

lemma dir_ray_pi {ι : Type*} [Fintype ι] {D : ι → Lab K}
    (p : Lab.Parts A D) (x : ∀ i, RayBeam (State G (D i)))
    (b : ∀ i, State G (D i)) {t} (ht : 0 ≤ t) :
    (pi p x).dir.ray (tensPi p b) t = tensPi p (fun i => (x i).dir.ray (b i) t) := by
  refine ray_eq _ (fun t => tensPi p fun i => (x i).dir.ray (b i) t) ht
    (∑ i, dist (b i) 0 ^ 2) (by simp) ?_ ?_
  · intro i j hi hj
    simp only [pi,dist_tensPi,dist_ray_sq _ _ hi hj,Finset.mul_sum]
  · intro i hi
    simp only [pi,dist_tensPi]
    exact Finset.sum_le_sum fun k _ => (x k).error_le (b k) hi

lemma dir_ray_take {L : Lab finiteKit} (x : RayBeam (R.Family G L))
    (b : R.Family G L) (w : PosReal) {t} (ht : 0 ≤ t) :
    (x.take w).dir.ray (repeated (b w)) t = repeated (x.dir.ray b t w) := by
  refine ray_eq _ (fun t => repeated (x.dir.ray b t w)) ht
    (w * dist b 0 ^ 2) (by simp) ?_ ?_
  · intro i j hi hj
    change dist (x.dir.ray b i w) (x.dir.ray b j w) ^ 2 = _
    rw [RateAtlas.Family.dist_sq_apply,dist_ray_sq _ _ hi hj,mul_left_comm]
    rfl
  · intro i hi
    change dist (x.dir.ray b i w) (x.point i w) ^ 2 ≤ _
    rw [RateAtlas.Family.dist_sq_apply]
    exact mul_le_mul_of_nonneg_left (x.error_le b hi) w.property.le

lemma dir_busemann_tens (x : RayBeam (State G A)) (y : RayBeam (State G B))
    (a c : State G A) (b d : State G B) :
    (x.tens y).dir.busemann (a ⊗ₑ b) (c ⊗ₑ d) =
      x.dir.busemann a c + y.dir.busemann b d := by
  refine tendsto_nhds_unique (Tits.tendsto_Q ..)
    (((x.dir.tendsto_Q a c).add (y.dir.tendsto_Q b d)).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Tits.Q, speed, dir_ray_tens x y a b ht, dist_tens_sq]
  simp only [tens]
  ring

lemma dir_busemann_pi {ι : Type*} [Fintype ι] {D : ι → Lab K}
    (p : Lab.Parts A D) (x : ∀ i, RayBeam (State G (D i)))
    (a b : ∀ i, State G (D i)) :
    (pi p x).dir.busemann (tensPi p a) (tensPi p b) =
      ∑ i, (x i).dir.busemann (a i) (b i) := by
  refine tendsto_nhds_unique (Tits.tendsto_Q ..)
    ((tendsto_finsetSum _ fun i _ => (x i).dir.tendsto_Q (a i) (b i)).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Tits.Q, speed, dir_ray_pi p x a ht, dist_tensPi]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

lemma dir_busemann_map {Y : Type*} [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
    (y : RayBeam Y) (f : X → Y) (hf : Isometry f)
    (h : ∀ t, 0 ≤ t → f (x.point t) = y.point t) (a b : X) :
    y.dir.busemann (f a) (f b) = x.dir.busemann a b := by
  have hv : x.variance = y.variance := by
    rw [variance_eq,variance_eq]
    rw [← x.start]
    rw [← hf.dist_eq,h 1 zero_le_one,h 0 le_rfl,y.start]
  refine tendsto_nhds_unique (Tits.tendsto_Q ..)
    ((x.dir.tendsto_Q a b).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Tits.Q,speed,dir_ray_map x y f hf h a ht,hf.dist_eq,hv]

lemma dir_busemann_take {L : Lab finiteKit} (x : RayBeam (R.Family G L))
    (a b : R.Family G L) (w : PosReal) :
    (x.take w).dir.busemann (repeated (a w)) (repeated (b w)) =
      w * x.dir.busemann a b := by
  refine tendsto_nhds_unique (Tits.tendsto_Q ..)
    (((x.dir.tendsto_Q a b).const_mul w.val).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp only [Tits.Q, speed, dir_ray_take x a w ht]
  have : dist (repeated (b w)) (repeated (x.dir.ray a t w)) ^ 2 =
      w * dist b (x.dir.ray a t) ^ 2 := RateAtlas.Family.dist_sq_apply ..
  rw [this]
  simp only [take]
  ring

lemma dir_busemann_scale (u : ℝ) (a b : X) :
    (x.scale u).dir.busemann a b = |u| * x.dir.busemann a b := by
  rcases eq_or_ne u 0 with rfl | hu
  · have : dist (x.scale 0).dir 0 ^ 2 = 0 := by rw [speed]; simp [scale]
    have h : (x.scale 0).dir = 0 := dist_eq_zero.mp (sq_eq_zero_iff.mp this)
    simp [h]
  refine tendsto_nhds_unique (Tits.tendsto_Q ..)
    ((((x.dir.tendsto_Q a b).comp
      (tendsto_id.const_mul_atTop (abs_pos.mpr hu)))).const_mul _ |>.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply,id_eq,Tits.Q, speed, dir_ray_scale x u a ht.le]
  simp only [scale, mul_pow,sq_abs]
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.RayBeam
