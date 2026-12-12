module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.Shared.Matrix.Shift
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

abbrev Gauge (n : Type) [DecidableEq n] [Fintype n] := ℂ → GL n ℂ

/-- Full connection matrix. -/
def flat (g : Gauge n) (z v : ℂ) : Mat n :=
  (g z)⁻¹.val * fderiv ℝ (fun x => (g x).val) z v

/-- Connection on each grade (D_H = d + head). -/
def head (p : n → ℤ) (g : Gauge n) (z v : ℂ) : Mat n :=
  shiftPart p p 0 (flat g z v)

/-- Connection projected from each grade to the grade one step below. -/
def theta (p : n → ℤ) (g : Gauge n) (z v : ℂ) : Mat n :=
  shiftPart p p (-1) (flat g z v)

def psi (p : n → ℤ) (g : Gauge n) (z v : ℂ) : Mat n :=
  theta p g z v + star (theta p g z v)

def starOne (A : ℂ → ℂ → Mat n) (z v : ℂ) : Mat n := star (A z v)

def wedge (A B : ℂ → ℂ → Mat n) (z v w : ℂ) : Mat n :=
  A z v * B z w - A z w * B z v

def extD (A : ℂ → ℂ → Mat n) (z v w : ℂ) : Mat n :=
  fderiv ℝ (A · w) z v - fderiv ℝ (A · v) z w

/-- Curvature of d+A. -/
def curv (A : ℂ → ℂ → Mat n) (z v w : ℂ) : Mat n :=
  extD A z v w + wedge A A z v w

def Regular (B : Pairing n) (F : ℂ → Filtration n) (z : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, B.Positive (F w) ∧ Horizontal F w

structure Ortho (B : Pairing n) (F : ℂ → Filtration n) (p : n → ℤ)
    (g : Gauge n) (z : ℂ) : Prop where
  frames : ∀ᶠ w in 𝓝 z, IteratedPeriods.PolarizedFlagFrame B (F w) p (g w).val
  smooth : ContDiffAt ℝ 2 (fun x => (g x).val) z

structure Split (p : n → ℤ) (g : Gauge n) (z : ℂ) : Prop where
  skew (v) : star (head p g z v) = -head p g z v
  hol (v) : theta p g z v = v • theta p g z 1
  decomp (v) : flat g z v = head p g z v + psi p g z v

structure Harmonic (p : n → ℤ) (g : Gauge n) (z : ℂ) : Prop extends Split p g z where
  theta_diff (v) : DifferentiableAt ℝ (theta p g · v) z
  head_diff (v) : DifferentiableAt ℝ (head p g · v) z
  closed (v w) :
    extD (theta p g) z v w +
      (wedge (head p g) (theta p g) z v w + wedge (theta p g) (head p g) z v w) = 0
  curvature (v w) :
    curv (head p g) z v w =
      -(wedge (theta p g) (starOne (theta p g)) z v w +
        wedge (starOne (theta p g)) (theta p g) z v w)

def Disk (B : Pairing n) (F : ℂ → Filtration n) : Prop :=
  ∀ z, ‖z‖ < 1 → B.Positive (F z) ∧ Horizontal F z

def DiskMap (φ : ℂ → ℂ) : Prop :=
  ∀ z, ‖z‖ < 1 → ‖φ z‖ < 1 ∧ AnalyticAt ℂ φ z

def Bound (n : Type) [DecidableEq n] [Fintype n] (C : ℝ) : Prop :=
  ∀ {B : Pairing n} {F : ℂ → Filtration n} {p : n → ℤ} {g : Gauge n},
    Disk B F → Ortho B F p g 0 →
      ∀ v, ‖theta p g 0 v‖ + ‖psi p g 0 v‖ ≤ C * (2 * ‖v‖)

class Schwarz : Prop where
  /-- C² local gauges, even with unitary connection matrix zero at the point. -/
  normal {n : Type} [DecidableEq n] [Fintype n]
      {B : Pairing n} {F : ℂ → Filtration n} {z : ℂ} {p : n → ℤ} {S : GL n ℂ} :
    Regular B F z → IteratedPeriods.PolarizedFlagFrame B (F z) p S.val →
      ∃ g, Ortho B F p g z ∧ g z = S ∧ ∀ v, head p g z v = 0
  gauge {n : Type} [DecidableEq n] [Fintype n]
      {B : Pairing n} {F : ℂ → Filtration n} {z : ℂ} :
    Regular B F z → ∃ p g, Ortho B F p g z
  harmonic {n : Type} [DecidableEq n] [Fintype n]
      {B : Pairing n} {F : ℂ → Filtration n} {z : ℂ} {p : n → ℤ} {g : Gauge n} :
    Regular B F z → Ortho B F p g z → Harmonic p g z
  pull {n : Type} [DecidableEq n] [Fintype n]
      {B : Pairing n} {F : ℂ → Filtration n} {φ : ℂ → ℂ} :
    Disk B F → DiskMap φ → Disk B (F ∘ φ)
  byRank (d : ℕ) : ∃ C > 0, ∀ m ≤ d, Bound (Fin m) C
  bound (n : Type) [DecidableEq n] [Fintype n] : ∃ C > 0, Bound n C

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
