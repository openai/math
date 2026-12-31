module

public import OAI.NumberTheory.Langlands.Jensen.TameDefs
public import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call
import OAI.Probability.Langlands.ConvexOrder.ConvexComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-! # Exponential moment bounds -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Jensen

open Geometry.Langlands Probability.Langlands

variable {μ ν : Measure ℝ} {c d M N : ℝ}

lemma ExpBound.mono (h : ExpBound μ c M) (hMN : M ≤ N) : ExpBound μ c N :=
  ⟨h.1, h.2.trans hMN⟩

lemma ExpBound.of_le (h : ExpBound μ c M) (hd : d ≤ c) : ExpBound μ d M := by
  have b (x : ℝ) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (abs_nonneg x))
  have t : Integrable (fun x ↦ Real.exp (d * |x|)) μ :=
    h.1.mono' (by fun_prop) <| .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact b x
  exact ⟨t, (integral_mono t h.1 b).trans h.2⟩

lemma ExpBound.of_pair
    (h : Integrable (fun x ↦ Real.exp (c * x)) μ)
    (h' : Integrable (fun x ↦ Real.exp (-c * x)) μ)
    (b : ∫ x, Real.exp (c * x) ∂μ ≤ M)
    (b' : ∫ x, Real.exp (-c * x) ∂μ ≤ N) :
    ExpBound μ c (M + N) := by
  have w (x : ℝ) : Real.exp (c * |x|) ≤ Real.exp (c * x) + Real.exp (-c * x) := by
    rcases abs_choice x with e|e <;> rw [e]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

  have t : Integrable (fun x ↦ Real.exp (c * |x|)) μ :=
    (h.add h').mono' (by fun_prop) <| .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact w x
  refine ⟨t, (integral_mono t (h.add h') w).trans ?_⟩
  rw [integral_add' h h']
  exact add_le_add b b'

lemma ExpBound.add (h : ExpBound μ c M) (k : ExpBound ν c N) :
    ExpBound (μ + ν) c (M + N) := by
  refine ⟨h.1.add_measure k.1, ?_⟩
  rw [integral_add_measure h.1 k.1]
  exact add_le_add h.2 k.2

lemma ExpBound.of_convexOrder (hc : 0 ≤ c) (ho : ConvexOrder μ ν) (h : ExpBound ν c M) :
    ExpBound μ c M := by
  have cv : ConvexOn ℝ univ (fun x ↦ Real.exp (c * |x|)) := by
    have g : ConvexOn ℝ univ (fun x ↦ c * |x|) :=
      (convexOn_norm (E := ℝ) convex_univ).smul hc
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    refine (Real.exp_monotone (g.2 hx hy ha hb hab)).trans ?_
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  exact ⟨ho.integrable cv h.1, (ho.integral_le cv h.1).trans h.2⟩

lemma expBound_map_mul (a : ℝ) :
    ExpBound (μ.map (a * ·)) c M ↔ ExpBound μ (c * |a|) M := by
  rw [ExpBound, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, abs_mul, ← mul_assoc, ExpBound]

lemma ExpBound.add_self (h : ExpBound (μ + μ) c (M + M)) : ExpBound μ c M := by
  have i := (integrable_add_measure.mp h.1).1
  have b := h.2
  rw [integral_add_measure i i, ← two_mul, ← two_mul] at b
  exact ⟨i, le_of_mul_le_mul_left b (by norm_num)⟩

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {x y z : X}

lemma ExpBound.symm (h : ExpBound (displacement x y) c M) :
    ExpBound (displacement y x) c M := by
  rw [← map_neg_displacement, show Neg.neg = ((-1 : ℝ) * ·) by ext; simp, expBound_map_mul]
  simpa using h

lemma half_convexOrder (x y z : X) :
    ConvexOrder ((displacement x z + displacement x z).map ((2:ℝ)⁻¹ * ·))
      (displacement x y + displacement y z) := by
  have i (x y : X) : Integrable (fun t ↦ t) (displacement x y) :=
    integrable_displacement ..
  have m : Measurable ((2:ℝ)⁻¹ * ·) := by fun_prop
  refine ⟨inferInstance, inferInstance, ?_, (i x y).add_measure (i y z), ?_, ?_, ?_⟩
  · rw [integrable_map_measure (by fun_prop) m.aemeasurable]
    exact ((i x z).add_measure (i x z)).const_mul _
  · rw [Measure.real, Measure.map_apply m MeasurableSet.univ, preimage_univ, ← Measure.real,
      measureReal_add_apply, measureReal_add_apply]
    simp
  · rw [integral_map m.aemeasurable (by fun_prop), integral_const_mul,
      integral_add_measure (i x z) (i x z), integral_add_measure (i x y) (i y z)]
    simp only [integral_displacement]
    ring
  · intro t
    have e := callPayoff_map_mul (displacement x z + displacement x z)
      (a := (2:ℝ)⁻¹) (by norm_num) (t + t)
    rw [show (2:ℝ)⁻¹ * (t+t) = t by ring] at e
    rw [e, callPayoff_add_measure (i x z) (i x z), callPayoff_add_measure (i x y) (i y z),
      callPayoff_displacement, callPayoff_displacement, callPayoff_displacement,
      ← gap_shift_shift y (shift x t) t, shift_shift]
    linarith [gap_triangle z (shift y t) (shift x (t+t))]

lemma ExpBound.triangle (hc : 0 ≤ c) (h : ExpBound (displacement x y) (2 * c) M)
    (k : ExpBound (displacement y z) (2 * c) M) :
    ExpBound (displacement x z) c M := by
  have v := (h.add k).of_convexOrder (by positivity) (half_convexOrder x y z)
  rw [expBound_map_mul, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),
    show 2 * c * 2⁻¹ = c by ring] at v
  exact v.add_self

private lemma approx {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    Real.exp s ≤ 1 + r⁻¹ * s + r * Real.exp (2 * s) := by
  rcases le_total (Real.exp s) r⁻¹ with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have w := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at w
    linarith [mul_le_mul_of_nonneg_right h hs]
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [two_mul, Real.exp_add, ← mul_assoc]
    apply le_mul_of_one_le_left (Real.exp_pos _).le
    simpa [hr.ne'] using mul_le_mul_of_nonneg_left h hr.le

lemma ExpBound.approx (hc : 0 ≤ c) (h : ExpBound (displacement x y) (2 * c) M)
    {r : ℝ} (hr : 0 < r) :
    ExpBound (displacement x y) c (BT.mass X + r⁻¹ * c * rdist x y + r * M) := by
  have i := (h.of_le (d := c) (by linarith)).1
  have j : Integrable (fun t ↦ r⁻¹ * c * |t|) (displacement x y) :=
    (integrable_displacement ..).abs.const_mul _
  have k : Integrable (fun t ↦ 1 + r⁻¹ * c * |t|) (displacement x y) :=
    (integrable_const _).add j
  have w : Integrable (fun t ↦ 1 + r⁻¹ * c * |t| + r * Real.exp (2 * c * |t|))
      (displacement x y) := k.add (h.1.const_mul _)
  refine ⟨i, (integral_mono i w (fun t ↦ ?_)).trans ?_⟩
  · simp only [mul_assoc]
    exact Jensen.approx (by positivity) hr
  · rw [integral_add k (h.1.const_mul _), integral_add (integrable_const _) j,
      integral_const, displacement_univ, smul_eq_mul, mul_one,
      integral_const_mul, integral_abs_displacement, integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.2 hr.le)

end OAI.NumberTheory.Langlands.Jensen
