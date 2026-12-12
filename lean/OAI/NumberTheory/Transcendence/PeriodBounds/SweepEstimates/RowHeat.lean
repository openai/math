module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Clamping
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Theta
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.DiskFields

/-!
# §G5: Heating rows at one scale (*Arithmetic estimates*)

Statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology
open LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
open Vec

/-! ## Curtains -/

/-- A convenient universal constant for both kinds of errors. -/
def error : ℝ := 10000

section

variable [Digit]

structure Curtains (A : Arena) [A.Fold] (P : PairGauge) (k C : ℝ) : Prop where
  inputs {a b : Pod A} (ha : Clamped k C a) (hb : Clamped k C b) :
    Edge a b ∧ Arc a b
  expense {a b : Pod A} (h : Arc a b) :
    P.H (clamp k C a) (clamp k C b) ≤ P.H a b + error / (2 * k)

end

/-- RegisterControl, continued from GateClaim:
product velocity bounds, Lip and H preservation. -/
class CurtainClaim : Prop where
  meter [Digit] : Matches gauge
  curtains [Digit] {P : PairGauge} (hP : Matches P)
      {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {k : ℝ} (hk : 1 ≤ k) (C : ℝ) :
    Curtains A P k C
  stopSpeed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold]
      {k : ℝ} (hk : 1 ≤ k) (C : ℝ) :
    speed (stop A k C) ≤ ENNReal.ofReal (32 / Real.sqrt k)
  products [Digit] (C : ℝ) :
    ∃ rate : ℕ → ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold]
      {k : ℝ} (_ : 1 ≤ k)
      {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Pod A),
      (∀ i, Clamped k C (x i)) →
      OrbitBound (StateSpace.cfamily x) (Real.exp (rate (Fintype.card ι) * k))

/-! ## Heating -/

section
variable [Digit]
variable {A : Arena}

abbrev Row (A : Arena) := Pod A × Pod A

def SetRow [A.Fold] (k C : ℝ) (x : Row A) : Prop :=
  Clamped k C x.1 ∧ Clamped k C x.2

/-- Heating returns the row whose homogeneous disk field is the heated
field. Identification below on clamped rows; otherwise an arbitrary fallback. -/
def heated (k : ℝ) (x : Row A) : Row A :=
  Classical.epsilon fun y =>
    y.1.Maxwell ∧ y.2.Maxwell ∧
    StateSpace.simmer (disk x.1 x.2) (CuspComparison.shallow k) = disk y.1 y.2

/-- Heat then clamp, the operation R in §§G5–6. -/
def step [A.Fold] (k C : ℝ) (x : Row A) : Row A :=
  (clamp k C (heated k x).1, clamp k C (heated k x).2)

/-- Comparison for heating two rows x, y. Squared distance for Euclidean
product distance nonexpansion. The Lip and cost statements concern the
*columns*, oriented from x to y. Use K=0 before clamping, uniform K after. -/
structure RowComparison (P : PairGauge) (k K : ℝ) (x y x' y' : Row A) : Prop where
  distance :
    dist x'.1 y'.1 ^ 2 + dist x'.2 y'.2 ^ 2 ≤
      dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2
  defect {s : ℝ} (hs : 0 ≤ s) :
    x'.1.Ds s y'.1 + x'.2.Ds s y'.2 ≤ x.1.Ds s y.1 + x.2.Ds s y.2 + ENNReal.ofReal K
  orbit1 : Arc x'.1 y'.1
  orbit2 : Arc x'.2 y'.2
  cost :
    P.H x'.1 y'.1 + P.H x'.2 y'.2 ≤ P.H x.1 y.1 + P.H x.2 y.2 + K / k

structure Warmth (A : Arena) [A.Fold] (P : PairGauge) (k C : ℝ) : Prop where
  identifies {x : Row A} (hx : SetRow k C x) :
    let y := heated k x
    Arc y.1 y.2 ∧
    StateSpace.simmer (disk x.1 x.2) (CuspComparison.shallow k) = disk y.1 y.2 ∧
    StateSpace.simmer (pairDisk x.1 x.2) (CuspComparison.shallow k) = pairDisk y.1 y.2
  base {x : Row A} (hx : SetRow k C x) (y : Row A) :
    StateSpace.simmer (disk x.1 x.2) (CuspComparison.shallow k) UpperHalfPlane.I =
      (pair y.1 y.2).act toF ↔ y = heated k x
  preserves {x : Row A} (hx : SetRow k C x) :
    SetRow k C (step k C x)
  compares {x y : Row A} (hx : SetRow k C x) (hy : SetRow k C y) :
    RowComparison P k 0 x y (heated k x) (heated k y) ∧
    RowComparison P k error x y (step k C x) (step k C y)

end

/-- Heat on clamped pairs, including Lemma G.6. -/
class HeatingClaim : Prop where
  meter [Digit] : Matches gauge
  warmth [Digit] {P : PairGauge} (hP : Matches P)
      {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {k : ℝ} (hk : 1 ≤ k) (C : ℝ) :
    Warmth A P k C

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
