module

public import Mathlib.Basic.Real.Basic

/-!
# Scale dials

Divisible trimming schedule.
All width numbers here are **denominators**, relative to a width set at the
arithmetic step. Each phase has its own auxiliary source and target units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

/-- Primary window stages: first (budget), second (after Hermite transfer),
third (after final transfer). -/
inductive Window
  | first
  | second
  | third
deriving DecidableEq, Repr

/-- Transfer phases. -/
inductive Phase
  | herm
  | finish
deriving DecidableEq, Repr

def Phase.broad : Phase → Window
  | .herm => .first
  | .finish => .second

def Phase.narrow : Phase → Window
  | .herm => .second
  | .finish => .third

/--
Scale parameters for a single arithmetic stage. The annulus and masks use
an exponent `D` that can be fixed sufficiently large. The basic widths
specified here are factors relative to the node width provided by the
arithmetic apparatus.
-/
structure Dial where
  /-- Parameter tending to infinity. Heights ∼ const · t^100. -/
  t : ℕ
  /-- Residue cardinality. -/
  Q : ℕ
  /-- Absolute ramification index. -/
  e : ℕ
  /-- Precision exponent, large but fixed (not the precision). -/
  D : ℕ
  /-- Final target shift. -/
  J : ℕ

namespace Dial

variable (d : Dial)

structure Positive : Prop where
  t_pos : 0 < d.t
  Q_pos : 0 < d.Q
  e_pos : 0 < d.e

def s : ℕ := d.t ^ d.D

/-- Precision for the sharp-motion comparison. -/
def depth : ℕ := d.s ^ 5 - d.s ^ 4

/-- The denominator factor N_* in annulus Jensen. -/
def Ns : ℕ := d.e * d.s ^ 5

/-- A divisible (eventually by every fixed power of two) auxiliary ratio.
Still log Z negligible compared to t^100. -/
def Z : ℕ := 2 ^ d.t

/-- Target shift in phase. -/
def targetShift : Phase → ℕ
  | .herm => 1
  | .finish => d.J

/-- Comparison ratio, Jensen weight. -/
def eta (phase : Phase) (j : ℕ) : ℝ :=
  ((d.Ns * d.Q ^ (d.targetShift phase - j) : ℕ) : ℝ)⁻¹

/-- Starting energy along the radial shell at width with denominator `k`.
Per unit depth-normalized temperature. -/
def energy (k : ℕ) : ℝ := ((k * d.Z : ℕ) : ℝ)⁻¹

/-- Relative multiplier (of width denominator) for the target unit. -/
def charge (phase : Phase) : ℕ :=
  d.Z * d.Ns * d.Q ^ d.targetShift phase

/-- Primary window denominator. -/
def win : Window → ℕ
  | .first => 1
  | .second => (1 * d.charge .herm) * d.Z
  | .third => ((1 * d.charge .herm) * d.Z * d.charge .finish) * d.Z

/-- Auxiliary source unit denominator. -/
def source (phase : Phase) (j : ℕ) : ℕ :=
  d.win phase.broad * (d.Z * d.Q ^ j)

/-- Auxiliary target unit denominator. -/
def target (phase : Phase) : ℕ :=
  d.win phase.broad * d.charge phase

theorem win_narrow (phase : Phase) : d.win phase.narrow = d.target phase * d.Z := by
  cases phase <;> rfl


theorem Z_pos : 0 < d.Z := pow_pos (by decide) _

theorem energy_pos {k : ℕ} (hk : 0 < k) : 0 < d.energy k :=
  inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hk d.Z_pos))

namespace Positive

variable {d} (h : d.Positive)
include h

theorem s_pos : 0 < d.s := pow_pos h.t_pos _

theorem Ns_pos : 0 < d.Ns := Nat.mul_pos h.e_pos (pow_pos h.s_pos _)

theorem charge_pos {phase} : 0 < d.charge phase :=
  Nat.mul_pos (Nat.mul_pos d.Z_pos h.Ns_pos) (pow_pos h.Q_pos _)

theorem win_pos {w} : 0 < d.win w := by
  cases w
  · exact Nat.zero_lt_succ _
  · exact Nat.mul_pos (Nat.mul_pos Nat.one_pos h.charge_pos) d.Z_pos
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Nat.one_pos h.charge_pos) d.Z_pos)
      h.charge_pos) d.Z_pos

theorem source_pos {phase j} : 0 < d.source phase j :=
  Nat.mul_pos h.win_pos (Nat.mul_pos d.Z_pos (pow_pos h.Q_pos _))

theorem target_pos {phase} : 0 < d.target phase := Nat.mul_pos h.win_pos h.charge_pos

end Positive

end Dial

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
