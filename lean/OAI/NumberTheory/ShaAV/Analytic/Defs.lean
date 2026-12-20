module

public import OAI.NumberTheory.RankCircuits.EC.World
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-!
# Local analytic estimates: basic definitions

We work with the absolute values of `RankCircuits.EC.World`, i.e.,
archimedean and nonarchimedean absolute values on ℂ obtained by
identifying ℂ with ℂ or ℂₚ by a field isomorphism.
The analytic toolkit here will let us control Taylor expansions in all
of them.

We call a function analytic on an open polydisc if it is uniformly
approximable by polynomials on each strictly smaller closed polydisc.
We'll give equivalent descriptions via power series.

These definitions are intended for a finite (possibly empty) set ι of
variables. No ambient topology needs to be installed; everything is
expressed using absolute values, to ease working with multiple absolute
values on the same field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*}

/-- Open polydisc at zero. -/
def disc (r : ι → ℝ) : Set (ι → ℂ) := {x | ∀ i, w.v (x i) < r i}

/-- Closed polydisc at zero. -/
def cdisc (r : ι → ℝ) : Set (ι → ℂ) := {x | ∀ i, w.v (x i) ≤ r i}

/-- Uniformly approximable by polynomials on a set. -/
def PolyApprox (s : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial ι ℂ, ∀ x ∈ s, w.v (p.eval x - f x) ≤ ε

/-- Analytic on an open polydisc at zero. -/
def Analytic (r : ι → ℝ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ s : ι → ℝ, (∀ i, s i < r i) → w.PolyApprox (w.cdisc s) f

/-- Analytic locally at a point. -/
def AnalyticAt (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ w.Analytic (fun _ => r) (fun y => f (x + y))

/-- A sum with respect to this absolute value. -/
def HasSum {α : Type*} (f : α → ℂ) (a : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset α, ∀ t : Finset α, s ⊆ t →
    w.v ((∑ i ∈ t, f i) - a) ≤ ε

/-- Evaluation as a convergent series. -/
def Sums (F : MvPowerSeries ι ℂ) (x : ι → ℂ) (y : ℂ) : Prop :=
  w.HasSum (fun d => MvPowerSeries.coeff d F * d.prod (fun i n => x i ^ n)) y

/-- Sum of a convergent power series. -/
def sum (F : MvPowerSeries ι ℂ) (x : ι → ℂ) : ℂ :=
  Classical.epsilon (w.Sums F x)

/-- Converges on the open polydisc at zero. -/
def Converges (r : ι → ℝ) (F : MvPowerSeries ι ℂ) : Prop :=
  ∀ x ∈ w.disc r, ∃ y, w.Sums F x y

/-- Convergence and a sup norm bound on the open polydisc at zero. -/
structure Gauss (r : ι → ℝ) (F : MvPowerSeries ι ℂ) (B : ℝ) : Prop where
  converges : w.Converges r F
  bound : ∀ x ∈ w.disc r, w.v (w.sum F x) ≤ B

/-- Represents the function by series summation on the open polydisc
at zero. -/
def HasSeries (r : ι → ℝ) (f : (ι → ℂ) → ℂ) (F : MvPowerSeries ι ℂ) : Prop :=
  ∀ x ∈ w.disc r, w.Sums F x (f x)

/-- Power series at zero of a function analytic at zero. -/
def series (f : (ι → ℂ) → ℂ) : MvPowerSeries ι ℂ :=
  Classical.epsilon (fun F => ∃ r, (∀ i, 0 < r i) ∧ w.HasSeries r f F)

/-- Power series at a point, of a function analytic there. -/
def seriesAt (f : (ι → ℂ) → ℂ) (x : ι → ℂ) : MvPowerSeries ι ℂ :=
  w.series (fun y => f (x + y))

end OAI.NumberTheory.RankCircuits.EC.World
