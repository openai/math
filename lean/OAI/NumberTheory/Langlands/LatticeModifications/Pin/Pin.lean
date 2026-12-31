module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Two-temperature axis probe

Vary two temperatures on an edge to measure one axial coordinate.
In contrast to constant-temperature perturbations, vary both
temperatures proportionally to clock time; this makes the integrated
response again the minimum of two lines.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Positive band of clock time (after `exp`, and *after* translating
for the chosen recut), with available depth. -/
@[ext] structure Pin where
  lo : ℝ
  hi : ℝ
  depth : ℝ

namespace Pin

@[ext] structure Knob where
  h : ℝ
  a : ℝ
  b : ℝ

instance : Zero Knob := ⟨⟨0, 0, 0⟩⟩

variable (J : Pin)

def width := J.hi - J.lo
def power := (J.hi ^ 2 - J.lo ^ 2) / 2
def cap := J.lo * J.depth

structure Open : Prop where
  lo_pos : 0 < J.lo
  lt : J.lo < J.hi
  depth_pos : 0 < J.depth

/-- Temperatures must fit inside the available duration,
and the duration must fit inside the available depth. -/
structure Fits (x : Knob) : Prop where
  a_nonneg : 0 ≤ x.a
  b_nonneg : 0 ≤ x.b
  a_le : J.hi * x.a ≤ x.h
  b_le : J.hi * x.b ≤ x.h
  le : x.h ≤ J.cap

/-- Metric model. -/
def sq (base : ℝ) (x y : Knob) : ℝ :=
  base * (x.h - y.h) ^ 2 + J.power * ((x.a - y.a) ^ 2 + (x.b - y.b) ^ 2)

/-- Response model at an axial depth test. -/
def bill (base depth : ℝ) (x : Knob) : ℝ :=
  base * x.h + J.width * min (x.a + depth) x.b

variable {J}

lemma Open.hi_pos (h : J.Open) : 0 < J.hi := h.lo_pos.trans h.lt

lemma Open.width_pos (h : J.Open) : 0 < J.width := sub_pos.mpr h.lt

lemma power_eq (J : Pin) :
    J.power = J.width * ((J.hi + J.lo) / 2) := by
  unfold power width; linarith

lemma Open.power_pos (h : J.Open) : 0 < J.power := by
  rw [power_eq]; exact mul_pos h.width_pos (half_pos (add_pos h.hi_pos h.lo_pos))

lemma Open.cap_pos (h : J.Open) : 0 < J.cap := mul_pos h.lo_pos h.depth_pos

lemma Open.fits_zero (h : J.Open) : J.Fits 0 :=
  ⟨le_rfl, le_rfl, (mul_zero _).le, (mul_zero _).le, h.cap_pos.le⟩

lemma Fits.nonneg {x : Knob} (f : J.Fits x) (h : J.Open) : 0 ≤ x.h :=
  (mul_nonneg h.hi_pos.le f.a_nonneg).trans f.a_le

lemma Fits.le_sq_zero {x : Knob} (f : J.Fits x) (h : J.Open) (base : ℝ) :
    J.sq base x 0 ≤ (base + 1) * x.h^2 := by
  change base * (x.h - 0)^2 + ((J.hi^2 - J.lo^2)/2) *
    ((x.a - 0)^2 + (x.b - 0)^2) ≤ _
  have ha := pow_le_pow_left₀ (mul_nonneg h.hi_pos.le f.a_nonneg) f.a_le 2
  have hb := pow_le_pow_left₀ (mul_nonneg h.hi_pos.le f.b_nonneg) f.b_le 2
  linarith [sq_nonneg (J.lo*x.a), sq_nonneg (J.lo*x.b)]

lemma Fits.bill_le {x : Knob} (f : J.Fits x) (h : J.Open) (base d : ℝ) :
    J.bill base d x ≤ (base + 1) * x.h := by
  have : J.width * min (x.a+d) x.b ≤ J.hi * x.b :=
    mul_le_mul_of_nonneg (sub_le_self _ h.lo_pos.le) (min_le_right _ _) h.width_pos.le f.b_nonneg
  unfold bill
  linarith [f.b_le]

end Pin

end OAI.NumberTheory.Langlands.LatticeModifications
