module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


/-- Saturation to `[-a,a]` for nonnegative `a`, extended oddly. -/
def clip (a x : ℝ) : ℝ := (|a+x| - |a-x|) / 2

lemma clip_comm (a x : ℝ) : clip a x = clip x a := by
  rw [clip, clip, add_comm, abs_sub_comm]

lemma clip_zero (a : ℝ) : clip a 0 = 0 := by simp [clip]

lemma clip_neg (a x : ℝ) : clip a (-x) = -clip a x := by
  rw [clip, clip, sub_neg_eq_add, ← sub_eq_add_neg]
  linarith

lemma clip_neg_left (a x : ℝ) : clip (-a) x = -clip a x := by
  rw [clip_comm, clip_neg, clip_comm]

lemma clip_scale {s : ℝ} (hs : 0 ≤ s) (a x : ℝ) :
    clip (s*a) (s*x) = s * clip a x := by
  rw [clip, clip, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hs]
  ring

lemma clip_sub_le (a x y : ℝ) : |clip a x - clip a y| ≤ |x-y| := by
  have h₁ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a+x) (a+y))
  have h₂ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a-y) (a-x))
  rw [show a+x-(a+y)=x-y by ring] at h₁
  rw [show a-y-(a-x)=x-y by ring] at h₂
  rw [clip, clip, abs_le]
  constructor <;> linarith

lemma clip_sub_left_le (a b x : ℝ) : |clip a x - clip b x| ≤ |a-b| := by
  rw [clip_comm a, clip_comm b]
  exact clip_sub_le ..

lemma clip_le (a x : ℝ) : |clip a x| ≤ |x| := by
  simpa [clip_zero] using clip_sub_le a x 0

lemma clip_le_left (a x : ℝ) : |clip a x| ≤ |a| := by
  rw [clip_comm]; exact clip_le ..

lemma clip_of_abs_le {a x : ℝ} (h : |x| ≤ a) : clip a x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [clip, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

lemma clip_eq_min_max {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : clip a x = min a (max (-a) x) := by
  unfold clip
  rw [abs_eq_max_neg, abs_eq_max_neg]
  grind

lemma clip_wave (a x y : ℝ) :
    clip (a+y) x + clip (a-y) x = clip a (x+y) + clip a (x-y) := by
  unfold clip
  ring_nf

@[fun_prop] lemma continuous_clip : Continuous fun p : ℝ × ℝ => clip p.1 p.2 := by
  unfold clip; fun_prop

@[fun_prop] lemma measurable_clip : Measurable fun p : ℝ × ℝ => clip p.1 p.2 :=
  continuous_clip.measurable

end OAI.NumberTheory.RankCircuits.Window
