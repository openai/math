module

import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.Langlands.CAT0Flat
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.Loom
import OAI.NumberTheory.Langlands.ConeContraction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.FieldSimp

/-!
# Heat comparison

Core metric ingredient in the analytical transfer step. Two squared
distance inequalities, together with one (sharp to first order)
lower bound, pin down the heated graph to small error.
Also collect helper lemmas transporting this input along isometries.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom

open Langlands

open _root_.Filter Topology

def error (l D : ℝ) : ℝ := 2 * √((5*l + 3) / D)

lemma error_limit (l : ℝ) : Tendsto (error l) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero,mul_zero] using!
    (tendsto_const_nhds.div_atTop (a := 5*l+3) tendsto_id).sqrt.const_mul 2

variable {X : Type} [MetricSpace X]
  {l D : ℝ}

private lemma angle_bound [CAT0 X] (h : 1 ≤ D) (x y z : X)
    (near : dist x z ^ 2 ≤ l)
    (far : dist z y ^ 2 ≤ D ^ 2 * l - 2*D*(2*l - 1) + 8*l)
    (hard : D ^ 2 * l - 2*D*(l - 1) - 1 ≤ dist x y ^ 2) :
    dist (interp x y D⁻¹) z ≤ √((5*l + 3) / D) := by
  apply Real.le_sqrt_of_sq_le
  have p : 0 < D := zero_lt_one.trans_le h
  have p' := (inv_pos.mpr p).le
  have q := inv_le_one_of_one_le₀ h
  have q' := sub_nonneg.mpr q
  rw [dist_comm] at far
  refine (dist_interp_sq_le x y z p' q).trans
    ((sub_le_sub (add_le_add
      (mul_le_mul_of_nonneg_left near q')
      (mul_le_mul_of_nonneg_left far p'))
      (mul_le_mul_of_nonneg_left hard (by positivity))).trans ?_)
  field_simp
  linarith

variable [Zero X] {V i G k j : X}

lemma Boils.warm_close [CAT0 X] (b : Boils l D V i G k j) (hard : Hard l D V i G)
    (h : 1 ≤ D) (z : X)
    (near : dist (coneAdd V G) z ^ 2 ≤ l)
    (far : dist z (coneAdd V (dilate D i)) ^ 2 ≤ D ^ 2 * l - 2*D*(2*l - 1) + 8*l) :
    dist z (warm V i k j) ≤ error l D := by
  rw [error,two_mul]
  refine (dist_triangle_left ..).trans
    (add_le_add (angle_bound h _ _ _ near far hard)
      (angle_bound h _ _ _ b.near b.far hard))

variable {Y : Type} [MetricSpace Y] [Zero Y] [CAT0Cone X] [CAT0Cone Y] {f : X → Y}

lemma boils_map (hf : Isometry f) (h0 : f 0 = 0) :
    Boils l D (f V) (f i) (f G) (f k) (f j) ↔ Boils l D V i G k j := by
  constructor <;> rintro ⟨a,b⟩ <;> constructor
  all_goals simp only [warm, ← hf.coneAdd h0, ← hf.dilate h0, hf.dist_eq] at *
  all_goals assumption

lemma hard_map (hf : Isometry f) (h0 : f 0 = 0) :
    Hard l D (f V) (f i) (f G) ↔ Hard l D V i G := by
  simp only [Hard, ← hf.dilate h0, ← hf.coneAdd h0,hf.dist_eq]

/-- The smoothing of two temperatures on orthogonal blocks is the
vertical plus their sum, as soon as the two distance estimates hold. -/
lemma two_blocks {a b z : X} (h : FlatTriangle a b V) (p : pairing a b = 0)
    (da : dist z (coneAdd V (dilate 2 a)) ^ 2 ≤ pairing a a + pairing b b)
    (db : dist z (coneAdd V (dilate 2 b)) ^ 2 ≤ pairing a a + pairing b b) :
    z = coneAdd V (coneAdd a b) := by
  let x := coneAdd V (dilate 2 a)
  let y := coneAdd V (dilate 2 b)
  have d : dist x y = dist (dilate 2 a) (dilate 2 b) := by
    unfold x y
    rw [coneAdd_comm,coneAdd_comm V, ((h.dilate_left 2).dilate_middle 2).dist_coneAdd]
  have e : pairing a a + pairing b b = ((1/2) * dist x y) ^ 2 := by
    rw [d, dist_dilate _ _ zero_le_two, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul,
      dist_sq_eq, pairing_self,pairing_self,p]
    ring
  rw [coneAdd.eq_1 a b, dilate_interp]
  have hf : ∀ a b, dist (coneAdd V a) (coneAdd V b) ≤ dist a b :=
    fun a b => by simpa using dist_coneAdd_le V a V b
  rw [map_interp_of_dist_eq hf d]
  refine eq_interp (by norm_num) (by norm_num) (le_of_sq_le_sq (da.trans e.le) (by positivity)) ?_
  rw [show (1:ℝ)-1/2=1/2 by norm_num]
  exact le_of_sq_le_sq (db.trans e.le) (by positivity)

/-- A horizontal energy estimate survives adding the vertical. -/
lemma boil_far (y : X) (eq : warm V i k j = coneAdd V y)
    (ni : pairing i i = l) (ny : pairing y y ≤ 8*l)
    (p : 2*l - 1 ≤ pairing y i) (h : 0 ≤ D) :
    dist (warm V i k j) (coneAdd V (dilate D i)) ^ 2 ≤
      D ^ 2 * l - 2*D*(2*l - 1) + 8*l := by
  rw [eq]
  refine (pow_le_pow_left₀ dist_nonneg (dist_coneAdd_le ..) 2).trans ?_
  rw [dist_self, zero_add, dist_sq_eq, dist_dilate_zero _ h, pairing_dilate_right _ _ h, mul_pow,
    ← pairing_self i, ← pairing_self y, ni]
  linear_combination ny + 2*D*p

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom
