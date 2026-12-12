module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The stops and clamp (*Arithmetic estimates* §G.5)

Definitions and first statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open MeasureTheory

section

variable [Digit]
variable {A : Arena} {t : Therm}

/-- Dilations indexed by a unit interval, starting at `Ck`. -/
def pane (k C : ℝ) (x : ComplexState A t Unit) (s : ℝ) : ComplexState A t Unit :=
  x.dial ((C + s) * k)

/-- The Fréchet criterion to identify our interval barycenter. -/
def Average (f : ℝ → ComplexState A t Unit) (x : ComplexState A t Unit) : Prop :=
  ∀ y : ComplexState A t Unit,
    (∫ s in Set.Ioc (0 : ℝ) 1, dist (f s) x ^ 2) ≤
    ∫ s in Set.Ioc (0 : ℝ) 1, dist (f s) y ^ 2

/-- Specification: average the interval of dilations. -/
def roll (k C : ℝ) (x : ComplexState A t Unit) : ComplexState A t Unit :=
  Classical.epsilon (Average (pane k C x))

/-- Complex marker. -/
def lantern (A : Arena) [A.Fold] (t : Therm) : ComplexState A t Unit :=
  (StateSpace.marker A t).toComplex

abbrev Pod (A : Arena) := ComplexState A Therm.unit Unit

/-- For the upper stop, reflect the parameter interval. -/
def mirror (C : ℝ) : ℝ := - (C + 1)

def stop (A : Arena) [A.Fold] (k C : ℝ) : Pod A :=
  roll k C (lantern A Therm.unit)

section

variable [A.Fold]

/-- RegisterControl a node: compare it with the lower stop retaining the higher
output, then with the upper stop retaining the lower output. -/
def clamp (k C : ℝ) (x : Pod A) : Pod A :=
  (x.highOut (stop A k C)).lowOut (stop A k (mirror C))

/-- The range of clamping nodes. -/
def Clamped (k C : ℝ) (y : Pod A) : Prop :=
  ∃ x : Pod A, x.Maxwell ∧ clamp k C x = y

end

structure Gate (A : Arena) [A.Fold] (k C : ℝ) (b : Bond) : Prop where
  integrable (x : Pod A) :
    IntegrableOn (fun s => dist (pane k C (lantern A Therm.unit) s) x ^ 2) (Set.Ioc (0 : ℝ) 1)
  average (x : Pod A) :
    Average (pane k C (lantern A Therm.unit)) x ↔ x = stop A k C
  node : (stop A k C).Maxwell
  close : (stop A k C).Close b k
  slow (s t : ℝ) :
    dist ((stop A k C).dial s) ((stop A k C).dial t) ≤ 32 / Real.sqrt k * |s - t|
  clamp_node {x : Pod A} (hx : Clamped k C x) : x.Maxwell
  clamp_close (x : Pod A) : (clamp k C x).Close b k
  nonexpanding (x y : Pod A) : dist (clamp k C x) (clamp k C y) ≤ dist x y
  defect {s : ℝ} (hs : 0 ≤ s) (x y : Pod A) :
    (clamp k C x).Ds s (clamp k C y) ≤ x.Ds s y + 2

end

/-- First stop and clamp estimates of §G.5 (*Arithmetic estimates*).
Uniform for a given C (so also applies at the reflected C). -/
def GateClaim : Prop :=
  ∀ [Digit] (C : ℝ), ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold],
    ∀ k : ℝ, 1 ≤ k → Gate A k C b

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
