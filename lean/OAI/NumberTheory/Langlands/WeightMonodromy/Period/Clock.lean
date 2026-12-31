module

public import OAI.SetTheory.Langlands.Few
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Period test parameters

`Challenge`: spread + test parameters. `Run`: challenge + clock.
We always use `UFrame.omega` for the outer ultralimit; `i : ℕ` indexes
the sequence of positive integer ticks `t`.

All growth data are here, independent of auxiliary scales such as
window widths and auxiliary layouts. There is one tag per final shift,
counting repeats.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open SetTheory.Langlands

open Filter

/-- Parameters for a rank or power challenge; no test coefficients. -/
structure Challenge where
  P : Spread
  /-- Rank challenge (`false` for powers)? -/
  rank : Bool
  m : ℕ
  amp : ℕ
  /-- Shift slope. -/
  M : ℕ
  /-- Shift offset. -/
  j₀ : ℕ
  /-- Height multiplier. -/
  N : ℕ
  d_le : P.d ≤ m
  N_big : 1 + P.δ * (P.f * P.α) * M ≤ N
  few (s : Bool) : ∃ k, ∀ n, FewAdd k ((P.sheet s).codec.τ (n := n))

namespace Challenge

open ArithmeticGeometry.Langlands

variable (c : Challenge)

/-- Page dimensions. -/
abbrev C : Canvas := ⟨c.P.d, c.m, c.amp⟩

/-- First word height. -/
def n (t : ℕ) : ℕ := c.N * t ^ 100

/-- Prefix breadth. -/
def b (t : ℕ) : ℕ := cond c.rank 0 (t ^ 100)

/-- Cut for last slot. -/
def B (t : ℕ) : ℕ := cond c.rank 0 ((1 + c.P.δ * (c.P.f * c.P.α) * c.M) * t ^ 100)

def cut (t : ℕ) (k : c.C.Tags) : ℕ := if k.val < c.m then c.b t else c.B t

/-- Last shift. -/
def late (t : ℕ) : ℕ := cond c.rank c.m (c.j₀ + c.P.first.k * c.M * t ^ 100)

def shift (t : ℕ) (k : c.C.Tags) : ℕ := if k.val < c.m then k.val else c.late t

/-- Larger than all the shifts (final target). -/
def J (t : ℕ) : ℕ := c.m + c.late t + 1

/-- Relative prefix mass. -/
def ε : ℝ := cond c.rank 0 (1 / (c.N : ℝ))

/-- Hidden fraction. -/
def hidden : ℝ := cond c.rank 1 c.ε

/-- Ratio for balancing heights. -/
def ratio : ℝ := Real.log c.P.first.codec.base / Real.log c.P.second.codec.base

/-- Second word height. -/
def n' (t : ℕ) : ℕ := ⌈c.ratio * (c.n t : ℝ)⌉₊

/-- Word height on either side. -/
abbrev height (t : ℕ) (s : Bool) : ℕ := match s with | false => c.n t | true => c.n' t

/-- Word on one axis, first. -/
abbrev First (t : ℕ) := Word c.P.first.K (c.n t)

/-- Word on one axis, second. -/
abbrev Second (t : ℕ) := Word c.P.second.K (c.n' t)

/-- Word on one axis. -/
abbrev Chip (t : ℕ) (s : Bool) := Word (c.P.sheet s).K (c.height t s)

/-- Whole passive word. -/
abbrev Page (t : ℕ) := ∀ i : c.C.I, c.Chip t (c.C.side i)

theorem m_pos : 0 < c.m := lt_of_lt_of_le c.P.d_pos c.d_le

theorem N_pos : 0 < c.N := lt_of_lt_of_le (by omega) c.N_big

theorem ratio_pos : 0 < c.ratio :=
  div_pos (Real.log_pos c.P.first.codec.one_lt_base)
    (Real.log_pos c.P.second.codec.one_lt_base)

theorem n_pos {t : ℕ} (ht : 0 < t) : 0 < c.n t := Nat.mul_pos c.N_pos (by positivity)

theorem n'_pos {t : ℕ} (ht : 0 < t) : 0 < c.n' t :=
  Nat.ceil_pos.mpr (mul_pos c.ratio_pos (Nat.cast_pos.mpr (c.n_pos ht)))

theorem height_pos {t : ℕ} (ht : 0 < t) (s : Bool) : 0 < c.height t s := by
  cases s
  · exact c.n_pos ht
  · exact c.n'_pos ht

variable (t : ℕ)

theorem b_le : c.b t ≤ c.n t := by
  unfold b
  cases c.rank
  · exact Nat.le_mul_of_pos_left _ c.N_pos
  · exact Nat.zero_le _

theorem B_le : c.B t ≤ c.n t := by
  unfold B
  cases c.rank
  · exact Nat.mul_le_mul_right _ c.N_big
  · exact Nat.zero_le _

theorem cut_le (k : c.C.Tags) : c.cut t k ≤ c.n t := by
  rw [cut]
  split
  · exact c.b_le t
  · exact c.B_le t

theorem shift_lt (k : c.C.Tags) : c.shift t k < c.J t := by
  rw [shift, J]
  split <;> omega

@[simp]
theorem cut_zero : c.cut t 0 = c.b t := by simp [cut, c.m_pos]

@[simp]
theorem shift_zero : c.shift t 0 = 0 := by simp [shift, c.m_pos]

/-- Height unit for comparing lift sizes. -/
def vol (s : Bool) : ℝ :=
  (c.P.sheet s).codec.base ^ c.height t s

theorem n'_bounds : c.ratio * c.n t ≤ c.n' t ∧ c.n' t ≤ c.ratio * c.n t + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one
    (mul_nonneg c.ratio_pos.le (Nat.cast_nonneg (c.n t)))).le⟩

theorem balance : c.vol t false ≤ c.vol t true ∧
    c.vol t true ≤ c.vol t false * c.P.second.codec.base := by
  have h₁ := c.P.first.codec.base_pos
  have h₂ := c.P.second.codec.base_pos
  have l := Real.log_pos c.P.second.codec.one_lt_base
  have help : c.ratio * Real.log c.P.second.codec.base = Real.log c.P.first.codec.base :=
    div_mul_cancel₀ _ l.ne'
  change c.P.first.codec.base ^ c.n t ≤ c.P.second.codec.base ^ c.n' t ∧
    c.P.second.codec.base ^ c.n' t ≤ c.P.first.codec.base ^ c.n t * c.P.second.codec.base
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, ← help, ← mul_assoc, mul_comm _ c.ratio]
    exact mul_le_mul_of_nonneg_right (c.n'_bounds t).1 l.le
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) h₂.ne', Real.log_pow, Real.log_pow,
      ← help, ← mul_assoc, mul_comm _ c.ratio]
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right (c.n'_bounds t).2 l.le

end Challenge

/-- Sequence of clock ticks. -/
structure Clock where
  t : ℕ → ℕ
  t_pos (i : ℕ) : 0 < t i
  t_top : Tendsto t atTop atTop

theorem Clock.t_ultra (s : Clock) : Tendsto s.t UFrame.omega.f atTop :=
  s.t_top.mono_left UFrame.omega_le_atTop

/-- A challenge along an unbounded sequence. -/
structure Run extends Clock where
  c : Challenge

namespace Run

variable (r : Run)

abbrev P := r.c.P
abbrev C := r.c.C

abbrev n (i : ℕ) := r.c.n (r.t i)
abbrev n' (i : ℕ) := r.c.n' (r.t i)
abbrev b (i : ℕ) := r.c.b (r.t i)
abbrev B (i : ℕ) := r.c.B (r.t i)
abbrev cut (i : ℕ) := r.c.cut (r.t i)
abbrev shift (i : ℕ) := r.c.shift (r.t i)
abbrev J (i : ℕ) := r.c.J (r.t i)
abbrev height (i : ℕ) := r.c.height (r.t i)

abbrev First (i : ℕ) := r.c.First (r.t i)
abbrev Second (i : ℕ) := r.c.Second (r.t i)
abbrev Chip (i : ℕ) := r.c.Chip (r.t i)
abbrev Page (i : ℕ) := r.c.Page (r.t i)

end Run
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
