module

public import OAI.NumberTheory.Transcendence.Geo.SA.ComplexDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Analytic.Basic

/-!
# Box integrals

A box integral is taken over a closed cube. Its integrand is semialgebraic
over the real algebraic numbers and holomorphic in a neighborhood of the
parameters and the cube. We use total functions with local regularity conditions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume

open Set Filter Topology Geo

variable {ι X : Type*}

/-- Real unit cube. -/
abbrev cube (ι : Type*) : Set (ι → ℝ) := Icc 0 1

/-- Coordinate inclusion. -/
def cplx (x : ι → ℝ) : ι → ℂ := fun i => x i

/-- The cube as a subset of complex parameter space. -/
def ccube (ι : Type*) := cplx '' cube ι

variable [Fintype ι]

/-- Integrate on the real cube. -/
def quad (f : (ι → ℂ) → ℂ) : ℂ := ∫ t in cube ι, f (cplx t)

variable [NormedAddCommGroup X] [NormedSpace ℂ X] [SACoord X]

/-- A box-integral presentation of `f` near `s`. The integrand
takes complex parameters and complexified cube variables; on the
real contours we integrate with respect to product Lebesgue measure.
We require `F` semialgebraic globally for convenience. -/
def Rep (s : Set X) (f : X → ℂ) (F : X × (ι → ℂ) → ℂ) : Prop :=
  SA ∅ F ∧
    AnalyticOnNhd ℂ F (s ×ˢ ccube ι) ∧
    ∀ᶠ x in 𝓝ˢ s, f x = quad (fun t => F (x,t))

/-- `f` has a box-integral presentation near `s`. -/
def BoxOn (s : Set X) (f : X → ℂ) : Prop :=
  ∃ (d : ℕ) (F : X × (Fin d → ℂ) → ℂ), Rep s f F

/-- Germ variant. -/
def BoxAt (x : X) (f : X → ℂ) : Prop := BoxOn {x} f

/-- (Local) real restriction of a box function. -/
def RBoxAt (x : ι → ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ g, BoxAt (cplx x) g ∧ ∀ᶠ t in 𝓝 x, g (cplx t) = (f t : ℂ)

end OAI.NumberTheory.Transcendence.SemialgebraicVolume
