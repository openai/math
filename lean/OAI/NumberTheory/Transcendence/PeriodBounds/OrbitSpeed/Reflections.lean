module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurve
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SphereDegree

/-!
# Mirrors

Pinning the integrated-cost realization of every evaluation of M (*Arithmetic estimates* §G2).
The profiles are:
* a constant field on the sphere;
* a shear field on a torus (for the second axis we give the field
  in swapped basis, so the shear is again upper);
* a field on the sphere via the unitary line prescription;
* the disk field in elliptic basis.
In the last two we also allow relative rescaling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mirror
open SurfaceEnergy SurfaceMetric
open scoped ComplexConjugate

inductive Profile where
  | blank
  | axis (upper : Bool)
  | round (s : ℝ)
  | disk (s : ℝ)

def point : Profile → ℝ × ℝ
  | .blank => (0,0)
  | .axis true => (1,0)
  | .axis false => (0,1)
  | .round s => (Real.exp s * 1, Real.exp (-s) * (-1))
  | .disk s => (Real.exp s * 1, Real.exp (-s) * 1)

/-- Unitary taking second wire line to specified point of the sphere. -/
def Aim (g : Two) (z : OnePoint ℂ) : Prop :=
  star g * g = 1 ∧
    z.elim (g true true = 0 ∧ g false true ≠ 0) (Hits g)

def step (i : Bool) (z : ℂ) : Two := upper (if i then z else conj z)

section

variable [Digit] {A : Arena} {t : Therm}
local notation "N" => ComplexState A t Unit
local notation "Y" => ComplexState A t Bool
local notation "Q" => Bool × Bool

def SphereEnergy (f : OnePoint ℂ → Y) (k : ℝ) : Prop :=
  Lip f ∧ cost f = ENNReal.ofReal k

def DiskBill (R : LevelThreeModel) (a b : N) (k : ℝ) : Prop :=
  Arc a b ∧ (∃ ρ : deck R.p → Matrix (Q) (Q) ℤ, StateSpace.House R.g ρ (disk a b)) ∧
    StateSpace.price R.p (disk a b) = k

/-- Field given by the profile; realizes k. -/
def Render (T : CrossCharts) (g : ConformalMetric T.S) (R : LevelThreeModel) (a b : N) (k : ℝ) :
    Profile → Prop
  | .blank => SphereEnergy (fun _ => pair a b) k
  | .axis i =>
    ∃ (f : ℂ → Y) (ρ : deck T.p → Matrix (Q) (Q) ℤ),
      f 0 = (if i then pair a b else pair b a) ∧
      (∀ z w, f (z+w) = (f w).wire (step i z)) ∧
      StateSpace.House g ρ f ∧ StateSpace.price T.p f = k
  | .round s =>
    ∃ f : OnePoint ℂ → Y, SphereEnergy f k ∧
      ∀ z m, Aim m z → f z = (pair (a.dial s) b).wire m
  | .disk s => DiskBill R (a.dial s) b k

end

structure SetUp (T : CrossCharts) (g : ConformalMetric T.S) (R : LevelThreeModel) : Prop where
  fits : Fits .flat T.p g
  reflect (p : Profile) {u : ℝ} (hu : u ≠ 0) :
    ∃ C > (0 : ℝ),
      ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}, Matches P →
      ∀ {a b : ComplexState A t Unit}, Edge a b →
        Render T g R a b (C * P.M a b (u * (point p).1) (u * (point p).2)) p
  elliptic :
    ∃ C > (0 : ℝ),
      ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}, Matches P →
      ∀ {a b : ComplexState A t Unit}, Arc a b →
        DiskBill R a b (C * P.H a b)

structure Mirrors : Prop where
  aim (z : OnePoint ℂ) : ∃ m, Aim m z
  step_det (i z) : (step i z).det ≠ 0
  step_zero (i) : step i 0 = 1
  step_add (i z w) : step i (z+w) = step i z * step i w
  scans (α γ : ℝ) :
    ∃ (p : Profile) (u : ℝ),
      u ≠ 0 ∧ α = u * (point p).1 ∧ γ = u * (point p).2
  fields : ∃ T g R, SetUp T g R

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Mirror
