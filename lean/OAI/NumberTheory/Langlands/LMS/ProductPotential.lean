module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.Probability.Langlands.Call
public import OAI.NumberTheory.Langlands.LMS.IsPotential.Potential
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Potential for independent calls

V(a,b) := E[(x−a)⁺] E[(−y−b)⁺] for laws on ℝ.
This has an explicit potential decomposition (`IsPotential`) with
f(a,b) := E[min((x−a)⁺, (−y−b)⁺)] for independent x,y.
Thus the uniqueness lemma identifies f in any other such decomposition.

Only first moments needed. f determines call prices of x+y by shifting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ProductPotential

open MeasureTheory.Langlands Probability.Langlands
open _root_.MeasureTheory Filter Topology

/-- Overlap. -/
def overlap (x y : ℝ) : ℝ := min (max x 0) (max y 0)

theorem overlap_comm (x y : ℝ) : overlap x y = overlap y x := min_comm ..

theorem overlap_nonneg (x y : ℝ) : 0 ≤ overlap x y :=
  le_min (le_max_right ..) (le_max_right ..)

/-- Horizontal potential for the scalar pair. -/
def pot (x y : ℝ) : ℝ :=
  x * overlap x y - overlap x y ^ 2 / 2

/-- The overlap is the optimizer. -/
theorem le_pot (x y w : ℝ) (hw : 0 ≤ w) (hy : w ≤ max y 0) :
    x * w - w ^ 2 / 2 ≤ pot x y := by
  have : 0 ≤ (x - overlap x y) * (overlap x y - w) := by
    unfold overlap
    rcases le_total x 0 with h|h
    · rw [max_eq_right h, min_eq_left (le_max_right ..), sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr hw)

    rw [max_eq_left h]
    rcases le_total x (max y 0) with e|e
    · rw [min_eq_left e, sub_self, zero_mul]
    · rw [min_eq_right e]
      exact mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hy)
  unfold pot
  linear_combination this + (sq_nonneg (overlap x y - w)) / 2

theorem pot_nonneg (x y : ℝ) : 0 ≤ pot x y := by
  simpa using le_pot x y 0 le_rfl (le_max_right ..)

theorem pot_eq (x y : ℝ) :
    pot x y = max x 0 * overlap x y - overlap x y ^ 2 / 2 := by
  unfold pot
  rcases le_total x 0 with h|h
  · have : overlap x y = 0 := by
      rw [overlap, max_eq_right h, min_eq_left (le_max_right ..)]
    simp [this]
  · rw [max_eq_left h]

theorem pot_add (x y : ℝ) : pot x y + pot y x = max x 0 * max y 0 := by
  rw [pot_eq, pot_eq, overlap_comm y x, overlap]
  rcases le_total (max x 0) (max y 0) with h|h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

theorem pot_le (x y : ℝ) : ‖pot x y‖ ≤ max x 0 * max y 0 := by
  rw [Real.norm_of_nonneg (pot_nonneg ..), ← pot_add]
  exact le_add_of_nonneg_right (pot_nonneg ..)

theorem pot_sub (x a s y : ℝ) :
    pot (x - a) y - pot (x - s) y ≤ (s - a) * overlap (x - a) y := by
  rw [pot]
  linear_combination
    le_pot (x - s) y (overlap (x - a) y) (overlap_nonneg ..) (min_le_right ..)

private theorem split_overlap (x y : ℝ) :
    max x 0 - overlap x y = max (x - max y 0) 0 := by
  unfold overlap
  rcases le_total x (max y 0) with h|h
  · rw [min_eq_left (max_le h (le_max_right ..)), sub_self,
      max_eq_right (sub_nonpos.mpr h)]
  · rw [max_eq_left ((le_max_right ..).trans h), min_eq_right h,
      max_eq_left (sub_nonneg.mpr h)]

theorem overlap_error (x y s t : ℝ) :
    |max (x + y - s) 0 -
      (max (x - (s - t)) 0 - overlap (x - (s - t)) (-y - -t))| ≤ max (y - t) 0 := by
  rw [split_overlap]
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · have e : x + y - s - (x - (s - t) - max (-y - -t) 0) = max (y - t) 0 := by
      rcases le_total y t with h|h
      · rw [max_eq_left (sub_nonneg.mpr (neg_le_neg h)), max_eq_right (sub_nonpos.mpr h)]
        ring
      · rw [max_eq_right (sub_nonpos.mpr (neg_le_neg h)), max_eq_left (sub_nonneg.mpr h)]
        ring
    rw [e, abs_of_nonneg (le_max_right ..)]
  · rw [sub_self, abs_zero]
    exact le_max_right ..

variable (μ ν : Measure ℝ)

def V (a b : ℝ) : ℝ := callPayoff μ a * callPayoff (ν.map Neg.neg) b

def f (a b : ℝ) : ℝ :=
  ∫ z, overlap (z.1 - a) (-z.2 - b) ∂prodOrZero μ ν

def g (a b : ℝ) : ℝ :=
  ∫ z, pot (z.1 - a) (-z.2 - b) ∂prodOrZero μ ν

def h (a b : ℝ) : ℝ :=
  ∫ z, pot (-z.2 - b) (z.1 - a) ∂prodOrZero μ ν

variable {μ ν}

private theorem int_neg [IsFiniteMeasure ν] (hn : Integrable id ν) (b : ℝ) :
    Integrable (fun y => max (-y - b) 0) ν :=
  (hn.neg.sub (integrable_const b)).sup (integrable_const 0)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hm : Integrable id μ) (hn : Integrable id ν)

include hm hn

private theorem int_overlap (a b : ℝ) :
    Integrable (fun z => overlap (z.1 - a) (-z.2 - b)) (μ.prod ν) :=
  ((integrable_hinge hm a).comp_fst ν).inf ((int_neg hn b).comp_snd μ)

private theorem int_fst (a b : ℝ) :
    Integrable (fun z => pot (z.1 - a) (-z.2 - b)) (μ.prod ν) := by
  refine ((integrable_hinge hm a).mul_prod (int_neg hn b)).mono'
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun _ => pot_le ..)
  unfold pot overlap
  fun_prop

private theorem int_snd (a b : ℝ) :
    Integrable (fun z => pot (-z.2 - b) (z.1 - a)) (μ.prod ν) := by
  refine ((integrable_hinge hm a).mul_prod (int_neg hn b)).mono'
    (Continuous.aestronglyMeasurable ?_)
    (Eventually.of_forall fun _ => (pot_le ..).trans_eq (mul_comm ..))
  unfold pot overlap
  fun_prop

theorem isPotential :
    IsPotential (V μ ν) (g μ ν) (h μ ν) (f μ ν) where
  f_nonneg _ _ := integral_nonneg fun _ => overlap_nonneg ..
  g_nonneg _ _ := integral_nonneg fun _ => pot_nonneg ..
  h_nonneg _ _ := integral_nonneg fun _ => pot_nonneg ..
  add a b := by
    rw [g, h, prodOrZero_eq_prod, ← integral_add (int_fst hm hn ..) (int_snd hm hn ..),
      V, callPayoff_map measurable_neg.aemeasurable, callPayoff, ← integral_prod_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => pot_add ..)
  hor a b s := by
    have i := int_fst hm hn
    rw [g, g, f, prodOrZero_eq_prod, ← integral_sub (i ..) (i ..), ← integral_const_mul]
    exact integral_mono ((i ..).sub (i ..)) ((int_overlap hm hn ..).const_mul _)
      (fun _ => pot_sub ..)
  ver a b t := by
    have i := int_snd hm hn
    rw [h, h, f, prodOrZero_eq_prod, ← integral_sub (i ..) (i ..), ← integral_const_mul]
    refine integral_mono ((i ..).sub (i ..)) ((int_overlap hm hn ..).const_mul _) ?_
    intro z
    change _ - _ ≤ (t - b) * overlap _ _
    rw [overlap_comm]
    exact pot_sub ..

theorem continuous_f (b : ℝ) : Continuous (f μ ν · b) := by
  unfold f
  rw [prodOrZero_eq_prod]
  refine continuous_of_dominated (fun a => (int_overlap hm hn a b).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun z => ?_) ((int_neg hn b).comp_snd μ)
    (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_of_nonneg (overlap_nonneg ..)]
    exact min_le_right ..
  · unfold overlap
    fun_prop

theorem tendsto_V (a b : ℝ) :
    Tendsto (fun t => V μ ν (a + t) (b + t)) atTop (𝓝 0) := by
  simpa [V, Function.comp_def] using
    ((tendsto_callPayoff_atTop hm).comp (tendsto_atTop_add_const_left _ a tendsto_id)).mul
      ((tendsto_callPayoff_atTop (integrable_id_map_neg hn)).comp
        (tendsto_atTop_add_const_left _ b tendsto_id))

theorem unique {g' h' f' : ℝ → ℝ → ℝ}
    (p : IsPotential (V μ ν) g' h' f') : f' = f μ ν :=
  p.eq (isPotential hm hn) (tendsto_V hm hn) (continuous_f hm hn)

theorem integrable_conv : Integrable id (μ.conv ν) :=
  (integrable_id_map measurable_add.aemeasurable).mpr
    ((hm.comp_fst ν).add (hn.comp_snd μ))

theorem estimate (s t : ℝ) :
    |callPayoff (μ.conv ν) s - (callPayoff μ (s - t) - f μ ν (s - t) (-t))| ≤
      callPayoff ν t := by
  have fst : callPayoff μ (s - t) = ∫ z, max (z.1 - (s - t)) 0 ∂μ.prod ν := by
    rw [integral_fun_fst (fun x => max (x - (s - t)) 0)]
    simp [callPayoff]
  have snd : callPayoff ν t = ∫ z, max (z.2 - t) 0 ∂μ.prod ν := by
    rw [integral_fun_snd (fun y => max (y - t) 0)]
    simp [callPayoff]
  have i : Integrable (fun z => max (z.1 + z.2 - s) 0) (μ.prod ν) :=
    (((hm.comp_fst ν).add (hn.comp_snd μ)).sub (integrable_const s)).sup (integrable_const 0)
  have j := (integrable_hinge hm (s - t)).comp_fst ν
  have k := int_overlap hm hn (s - t) (-t)
  rw [fst, snd, Measure.conv, callPayoff_map measurable_add.aemeasurable,
    f, prodOrZero_eq_prod, ← integral_sub' j k, ← integral_sub i (j.sub k)]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (i.sub (j.sub k)).abs ((integrable_hinge hn t).comp_snd μ)
      (fun _ => overlap_error ..))

end OAI.NumberTheory.Langlands.LMS.ProductPotential
