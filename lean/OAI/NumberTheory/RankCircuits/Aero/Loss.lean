module

public import OAI.NumberTheory.RankCircuits.Aero.Trim
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Recovery losses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


def burden (b : Band) (M r s : ℝ) :=
  s * (M * b.a + b.b) + r

def loss (b : Band) (M r s : ℝ) :=
  2*s * Real.log (burden b M r s / (s * (b.a+b.b)))

variable {M r s : ℝ} (b : Band)

lemma burden_pos (h : 0 ≤ M) (hr : 0 ≤ r) (hs : 0 < s) :
    0 < burden b M r s :=
  add_pos_of_pos_of_nonneg (mul_pos hs
    (add_pos_of_nonneg_of_pos (mul_nonneg h b.pos.le) b.pos')) hr

@[simp] lemma loss_zero : loss b M r 0 = 0 := by simp [loss]

lemma loss_unit : loss b M 0 s =
    2*s * Real.log ((M*b.a+b.b)/(b.a+b.b)) := by
  by_cases hs : s = 0
  · simp [hs]
  rw [loss,burden,add_zero,mul_div_mul_left _ _ hs]


lemma loss_contact :
    Tendsto (loss b M r) (𝓝 0) (𝓝 0) := by
  by_cases hr : r = 0
  · simp only [hr,show loss b M 0 = _ from funext (fun _ => loss_unit b)]
    simpa using (continuous_id'.tendsto (0:ℝ) |>.const_mul 2).mul_const
      (Real.log ((M*b.a+b.b)/(b.a+b.b)))
  let c := b.a+b.b
  have hc : c ≠ 0 := (add_pos b.pos b.pos').ne'
  have f : Tendsto (burden b M r) (𝓝 0) (𝓝 r) := by
    simpa [burden] using (show Continuous (burden b M r) by unfold burden; fun_prop).tendsto 0
  have h := (((continuous_id'.tendsto (0:ℝ)).mul ((f.log hr).sub_const (Real.log c))).sub
    (Real.continuous_mul_log.tendsto 0)).const_mul 2
  rw [zero_mul,zero_mul,sub_self,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [f.eventually_ne hr] with x hx
  by_cases he : x = 0
  · simp [he]
  rw [loss, Real.log_div hx (mul_ne_zero he hc), Real.log_mul he hc]
  unfold c; ring

lemma loss_id (h : 0 ≤ M) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    2*s * Real.log (reach b) - 2*s * Real.log (2*s / burden b M r s)
      = loss b M r s := by
  rcases hs.eq_or_lt with e|e
  · simp [← e]
  rw [← mul_sub,← Real.log_div (reach_pos b).ne' (div_pos (mul_pos zero_lt_two e)
      (burden_pos b h hr e)).ne',reach,loss]
  congr 2
  field_simp
