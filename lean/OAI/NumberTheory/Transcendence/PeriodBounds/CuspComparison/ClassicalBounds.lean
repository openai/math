module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MeasurableBoundary
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformSeeds

/-! # Recording a lattice node on the boundary

Two senses of “almost all” in the informal introduction to F.6:

* bounded disks with the assertion outside a set of **arbitrarily small**
  measure (these are the ones we actually use);
* disks not necessarily bounded but with the assertion **a.e.**

In both cases the scale of the lattice here is one (horizontal and
vertical). So when using these disks to make the query itself the
center value, divide the disk and lattice by √k. We bound the
entropy both unconditionally and conditioned on boundary parameter.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

open ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic
open scoped UpperHalfPlane OAI.NumberTheory.Transcendence.Schanuel Classical

variable {X : Type}

/-- Unconditional probability of an index. -/
def mass (p : Law X) (j : Circle → X → Plane ℤ) (n : Plane ℤ) : ℝ :=
  ∫ ζ, p.prob (fun i => j ζ i = n) ∂circleMeasure

/-- The two entropy bounds for a random lattice node (any input law p). -/
structure Brief (j : Circle → X → Plane ℤ) (k C : ℝ) : Prop where
  summable (p : Law X) : Summable fun n => Real.negMulLog (mass p j n)
  unconditional (p : Law X) : (∑' n, Real.negMulLog (mass p j n)) ≤ Real.log k + C
  integrable (p : Law X) : Integrable (fun ζ => p.H (j ζ)) circleMeasure
  conditional (p : Law X) : (∫ ζ, p.H (j ζ) ∂circleMeasure) ≤ Real.log k + C

/-- Disk ending exponentially near the square lattice almost surely. -/
def NearLattice (x : ℂ) (j : Circle → Plane ℤ) (k C : ℝ) : Prop :=
  Measurable j ∧
    ∃ (f : ℂ → ℂ) (b : Circle → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = x ∧
      (∀ᵐ ζ ∂circleMeasure, Radial f ζ (b ζ)) ∧
      (∀ ζ, dist (b ζ) (knotPoint UpperHalfPlane.I 0 (j ζ)) ≤ holeRadius 2 k) ∧
      Integrable (fun ζ => dist (b ζ) x ^ 2) circleMeasure ∧
      (∫ ζ, dist (b ζ) x ^ 2 ∂circleMeasure) ≤ C * k

abbrev RoundTrip [Fintype X] (k R : ℝ) (x : X → ℂ) :=
  Voyage UpperHalfPlane.I 0 k R x

structure Quick [Fintype X] {k R} {x : X → ℂ} (v : RoundTrip k R x) (C ε : ℝ) :
    Prop where
  fair : Fair v C ε
  brief : Brief v.knot k C

/-- PhaseTest disks. For the bounded disks the estimate uses the convention
to record 0 in case of outer truncation failure. -/
class EntropyReadingBounds : Prop where
  truncated (B : ℝ) :
    ∃ C, ∀ (k : ℝ) (_ : 1 ≤ k) {X : Type} [Fintype X]
      (x : X → ℂ) (_ : ∀ i, ‖x i‖ ≤ B * √k) {ε : ℝ} (_ : 0 < ε),
        ∃ (R : ℝ) (v : RoundTrip k R x), Quick v C ε
  adrift (B : ℝ) :
    ∃ C, ∀ (k : ℝ) (_ : 1 ≤ k) {X : Type} [Fintype X]
      (x : X → ℂ) (_ : ∀ i, ‖x i‖ ≤ B * √k),
        ∃ j : Circle → X → Plane ℤ,
          (∀ i, NearLattice (x i) (fun ζ => j ζ i) k C) ∧ Brief j k C

section
variable [Digit] {ι : Type} [Fintype ι]

def sparkStart (k : ℝ) (q : Query ι) (i : Labels (dark ι k)) : ℂ :=
  (√k : ℝ) * ask q i

def land (A : Arena) (t : Therm) {k R : ℝ} {q : Query ι}
    (v : RoundTrip k R (sparkStart k q)) : DepthState A ι k :=
  ThetaGates.center (fun ζ => reread A t.l t.u (v.knot ζ))

end

/-- PhaseTest reading transfer, to pair with truncated disks. -/
class Broadcast : Prop where
  applies [Digit] {ι : Type} [Fintype ι] (t : Therm) (q : Query ι) (C : ℝ)
    (toll : ℝ → ℝ) :
    ∃ D b, ∀ {k R ε : ℝ}, 1 ≤ k →
      ε * width (Labels (dark ι k)) ≤ 1 →
      ∀ (v : RoundTrip k R (sparkStart k q)), Quick v C ε →
      ∀ (A : Arena) [A.FlagInterpolation] [A.Fold] (m : Meter A), m.Laws k toll →
        Kindle m t k q (land A t v) D b
  bounded [Digit] {ι : Type} [Fintype ι]
    (q : Query ι) {k : ℝ} (i : Labels (dark ι k)) :
    ‖sparkStart k q i‖ ≤ ‖q‖ * √k

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
