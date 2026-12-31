module

public import OAI.NumberTheory.Langlands.Jensen.TameDefs
public import OAI.NumberTheory.Langlands.Rack.Side
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Exponential moment estimates
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen.ExpBound

open Geometry.Langlands

open Rack MeasureTheory

variable {c M N : ℝ}

lemma conv_bound {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ExpBound μ c M) (hn : ExpBound ν c N) (hc : 0 ≤ c) :
    ExpBound (μ.conv ν) c (M*N) := by
  let f (t : ℝ) := Real.exp (c * |t|)
  have he (x y : ℝ) : f (x+y) ≤ f x * f y := by
    unfold f
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le ..) hc)
  have hmul : Integrable (fun z => f z.1 * f z.2) (μ.prod ν) :=
    hm.1.mul_prod hn.1
  have hi : Integrable (fun z => f (z.1 + z.2)) (μ.prod ν) :=
    hmul.mono' (by unfold f; fun_prop) (Filter.Eventually.of_forall fun z => by
      simpa [f, Real.norm_eq_abs] using he z.1 z.2)
  constructor
  · exact (integrable_map_measure (by fun_prop) measurable_add.aemeasurable).mpr hi
  · rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
    refine (integral_mono hi hmul (fun _ => he ..)).trans ?_
    rw [integral_prod_mul]
    exact mul_le_mul hm.2 hn.2 (by unfold f; positivity)
      (le_trans (by positivity) hm.2)

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A : Row C} {x y : S A}

lemma dist_sq_le (h : ExpBound (displacement x y) c M) (hc : 0 ≤ c) :
    c^2 / 4 * dist x y ^ 2 ≤ M - 1 := by
  have he (t : ℝ) : c^2 / 4 * t^2 + 1 ≤ Real.exp (c * |t|) := by
    calc
      _ ≤ (c * |t| / 2 + 1)^2 := by
        rw [← sq_abs t]
        nlinarith [mul_nonneg hc (abs_nonneg t)]
      _ ≤ Real.exp (c * |t| / 2)^2 := by
        gcongr
        exact Real.add_one_le_exp _
      _ = _ := by rw [sq, ← Real.exp_add, add_halves]
  have hi : Integrable (fun t => c^2/4 * t^2) (displacement x y) :=
    (memLp_displacement ..).integrable_sq.const_mul _
  have h' := (integral_mono (hi.add (integrable_const (1 : ℝ))) h.1 he).trans h.2
  simp only [Pi.add_apply] at h'
  rw [integral_add hi (integrable_const _), integral_const_mul,
    integral_sq_displacement, ← BTMetric.dist_eq_d₂, integral_const,
    displacement_univ, S.mass, one_smul] at h'
  exact le_sub_iff_add_le.mpr h'

private lemma gap_formula (i : Side) (x y : S A) (s : ℝ) :
    i.gap (shift y (-(i.orient s))) x =
      ∫ t, max (i.orient t - s) 0 ∂(displacement x y) := by
  cases i
  · simp only [Side.pos_gap, Side.pos_orient]
    rw [gap_shift_left, neg_neg, integral_max_displacement]
  · simp only [Side.neg_gap, Side.neg_orient]
    rw [gap_shift_right, neg_neg, ← integral_max_sub_displacement]
    simp only [sub_eq_add_neg, add_comm]

lemma exp_mul_gap (h : ExpBound (displacement x y) c M) (hc : 0 ≤ c)
    (i : Side) (s : ℝ) :
    (c * Real.exp (c*s)) * i.gap (shift y (-(i.orient s))) x ≤ M := by
  rw [gap_formula, ← integral_const_mul]
  have hor : Integrable (fun t => i.orient t) (displacement x y) := by
    cases i
    · exact integrable_displacement ..
    · exact (integrable_displacement ..).neg
  have hi : Integrable (fun t => max (i.orient t - s) 0) (displacement x y) :=
    (hor.sub (integrable_const _)).sup (integrable_const _)
  refine (integral_mono (hi.const_mul _) h.1 ?_).trans h.2
  intro t
  change (c * Real.exp (c*s)) * max (i.orient t - s) 0 ≤ Real.exp (c * |t|)
  rcases le_total (i.orient t - s) 0 with h | h
  · rw [max_eq_right h, mul_zero]; positivity
  rw [max_eq_left h]
  have hle : i.orient t ≤ |t| := by
    cases i
    · exact le_abs_self _
    · exact neg_le_abs _
  calc
    _ = (c * (i.orient t - s)) * Real.exp (c*s) := by ring
    _ ≤ Real.exp (c * (i.orient t - s)) * Real.exp (c*s) := by
      gcongr
      linarith [Real.add_one_le_exp (c * (i.orient t - s))]
    _ ≤ _ := by
      rw [← Real.exp_add, ← mul_add, sub_add_cancel]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hc)

end OAI.NumberTheory.Langlands.Jensen.ExpBound
