module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatComparisonPrinciple
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ExitEstimate

/-!
# Brownian stopping on disks (*Arithmetic estimates* §C.10)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Basin
open ThetaGates.Wiener MeasureTheory Set Filter Metric
open scoped Laplacian NNReal Topology

open SurfaceMetric

/-! ## Brownian motion up to exit

We use conformal coordinates on an open bounded region (e.g.,
the global plane coordinates on the disk of interest),
represented by `s : Set ℂ`, with metric `w` times Euclidean metric
tensor; `w` continuous positive to the boundary.
Brownian motion with generator metric Laplacian, up to exit, is
defined by the standard time change of planar Brownian motion.

The path is presented as a graph: as `t` goes from 0 to `departure`
(Euclidean Wiener time), the point is `here t` with elapsed time
`clock ... t`. Stop along this graph. In particular `door` gives the
time to stop for comparison up to the parabolic boundary. -/

/-- Euclidean Wiener motion (two independent standard coordinates,
start at `z`). -/
def here (z : ℂ) (ω : Paths) (t : ℝ) := move z ω t.toNNReal

def clock (w : ℂ → ℝ) (z : ℂ) (ω : Paths) (t : ℝ) : ℝ :=
  ∫ a in 0..t, w (here z ω a) / 2

def departure (s : Set ℂ) (z : ℂ) (ω : Paths) : ℝ := stop s z ω

def hit (s : Set ℂ) (w : ℂ → ℝ) (z : ℂ) (T : ℝ) (ω : Paths) : Set ℝ :=
  {t | 0 ≤ t ∧ (here z ω t ∉ s ∨ T ≤ clock w z ω t)}

def door (s : Set ℂ) (w : ℂ → ℝ) (z : ℂ) (T : ℝ) (ω : Paths) : ℝ :=
  sInf (hit s w z T ω)

def axes (t : ℝ) (x : Axis) : Axis :=
  ⟨fun u => x (min u t.toNNReal), by fun_prop⟩

def seen (t : ℝ) : Paths → Paths := Prod.map (axes t) (axes t)

/-- Stopping rule (`τ < t` determined mod null by the past up to
Wiener time `t`). Use with `τ` nonnegative a.e. -/
structure PathStoppingTime (P : Measure Axis) (τ : Paths → ℝ) : Prop where
  me : AEMeasurable τ (P.prod P)
  knows (t : ℝ) (ht : 0 ≤ t) :
    ∃ A : Set Paths, MeasurableSet A ∧ ∀ᵐ ω ∂P.prod P, τ ω < t ↔ seen t ω ∈ A

structure Chamber (s : Set ℂ) (w : ℂ → ℝ) : Prop where
  op : IsOpen s
  cp : IsCompact (closure s)
  cont : ContinuousOn w (closure s)
  pos (z) (hz : z ∈ closure s) : 0 < w z

structure PathFacts (s : Set ℂ) (w : ℂ → ℝ) (z : ℂ) (ω : Paths) : Prop where
  path : Continuous (here z ω)
  start : here z ω 0 = z
  least : IsLeast {t | 0 ≤ t ∧ here z ω t ∉ s} (departure s z ω)
  stays ⦃t⦄ : t ∈ Icc 0 (departure s z ω) → here z ω t ∈ closure s
  frontier : here z ω (departure s z ω) ∈ frontier s
  door (T : ℝ) (hT : 0 ≤ T) :
    IsLeast (hit s w z T ω) (door s w z T ω) ∧
    door s w z T ω ∈ Icc 0 (departure s z ω) ∧
    clock w z ω (door s w z T ω) = min T (clock w z ω (departure s z ω))
  zero : clock w z ω 0 = 0
  runs : StrictMonoOn (clock w z ω) (Icc 0 (departure s z ω))
  rate ⦃t⦄ (ht : t ∈ Icc 0 (departure s z ω)) :
    HasDerivWithinAt (clock w z ω) (w (here z ω t) / 2) (Icc 0 (departure s z ω)) t

def visit (d : ℝ → ℂ → ℝ) (w : ℂ → ℝ) (z : ℂ) (b : ℝ) (τ : Paths → ℝ) (ω : Paths) :=
  d (b - clock w z ω (τ ω)) (here z ω (τ ω))

structure Rules (s : Set ℂ) (w : ℂ → ℝ) (z : ℂ) (P : Measure Axis) : Prop where
  paths : ∀ᵐ ω ∂P.prod P, PathFacts s w z ω
  mean : Integrable (fun ω => clock w z ω (departure s z ω)) (P.prod P)
  exit : PathStoppingTime P (departure s z)
  cylinder (T : ℝ) (hT : 0 ≤ T) : PathStoppingTime P (door s w z T)
  /-- Dynkin formula: integrating metric Laplacian against elapsed time;
  pointwise, this uses Euclidean Laplacian / 2 against Wiener time. -/
  generator (f : ℂ → ℝ) (hf : ∀ x ∈ closure s, ContDiffAt ℝ 2 f x)
      (τ : Paths → ℝ) (h : PathStoppingTime P τ)
      (ht : ∀ᵐ ω ∂P.prod P, τ ω ∈ Icc 0 (departure s z ω)) :
    let g ω t := Δ f (here z ω t) / 2
    (∀ᵐ ω ∂P.prod P, IntervalIntegrable (g ω) volume 0 (τ ω)) ∧
    Integrable (fun ω => f (here z ω (τ ω))) (P.prod P) ∧
    Integrable (fun ω => ∫ t in 0..τ ω, g ω t) (P.prod P) ∧
    (∫ ω, f (here z ω (τ ω)) ∂P.prod P) =
      f z + ∫ ω, (∫ t in 0..τ ω, g ω t) ∂P.prod P
  stopping {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
      {d} (hd : Subcaloric s w d)
      (hc : ContinuousOn (Function.uncurry d) (Icc a b ×ˢ closure s)) :
    (let e := visit d w z b (door s w z (b - a))
     Integrable e (P.prod P) ∧ d b z ≤ ∫ ω, e ω ∂P.prod P) ∧
    ∀ {σ τ}, PathStoppingTime P σ → PathStoppingTime P τ →
      (∀ᵐ ω ∂P.prod P, 0 ≤ σ ω ∧ σ ω ≤ τ ω ∧ τ ω ≤ door s w z (b - a) ω) →
      Integrable (visit d w z b σ) (P.prod P) ∧
      Integrable (visit d w z b τ) (P.prod P) ∧
      (∫ ω, visit d w z b σ ω ∂P.prod P) ≤ ∫ ω, visit d w z b τ ω ∂P.prod P

def meanExit (P : Measure Axis) (s : Set ℂ) (w : ℂ → ℝ) (z : ℂ) :=
  ∫ ω, clock w z ω (departure s z ω) ∂P.prod P

/-- The tile for standard plane coordinates. -/
def Standard {k : Kind} (c : Tile k.Plane) : Prop :=
  c.target = univ ∧ (∀ x, c.symm x = k.coord x)

def pond {k : Kind} (x : k.Plane) (r : ℝ) : Set ℂ := k.coord '' ball x r

/-- Application to the disk in these coordinates. -/
structure BoundedFunctions {k : Kind} (c : Tile k.Plane) (x : k.Plane) (r : ℝ) : Prop where
  mem : k.coord x ∈ pond x r
  sub : closure (pond x r) ⊆ c.source
  image : c '' pond x r = ball x r
  chamber : Chamber (pond x r) (weight c)
  factor (z) (hz : z ∈ c.source) : weight c z = k.factor (c z) ^ 2
  leading (P) (h : Law P) (hr : r ≤ 1) :
    |meanExit P (pond x r) (weight c) (k.coord x) - r ^ 2 / 4| ≤ 3 * r ^ 3

class BrownianStopping : Prop where
  law : ∃! P, Law P
  prob {P} (h : Law P) : IsProbabilityMeasure P
  rules {s w} (hc : Chamber s w) {z} (hz : z ∈ s)
    {P} (h : Law P) : Rules s w z P
  coord (k : Kind) : ∃ c : Tile k.Plane, Standard c
  pond {k : Kind} {c : Tile k.Plane} (hc : Standard c)
    (x : k.Plane) (r : ℝ) (hr : 0 < r) : BoundedFunctions c x r
  euclidean (z : ℂ) (r : ℝ) (hr : 0 < r) :
    Chamber (ball z r) 1 ∧ z ∈ ball z r ∧
      ∀ P, Law P → meanExit P (ball z r) 1 z = r ^ 2 / 4
  restrict {s v : Set ℂ} {w d} (h : Subcaloric s w d) (hs : v ⊆ s) : Subcaloric v w d

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.Basin
