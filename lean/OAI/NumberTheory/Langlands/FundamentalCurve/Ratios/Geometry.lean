module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Generic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Convex.Extreme

/-!
# Geometry of the ratio set — statement of Paper 2 fc:orb:ratios
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ratios

open ArithmeticIntersections Arith Point Set
open scoped Ac

/-!
## Ratio geometry: lexicographic maxima
-/

section Priority

/-- A well-ordering of isomorphism classes, with one representative per class. -/
structure Priority (R : Arith) where
  ι : Type
  [order : LinearOrder ι]
  [wf : WellFoundedLT ι]
  obj : ι → R.C
  unique (i j : ι) : IsoA (obj i) (obj j) → i = j
  covers (X : R.C) : ∃ i, Nonempty (IsoA X (obj i))

attribute [instance] Priority.order Priority.wf

variable {R : Arith}

/-- Lexicographically greater or equal (for a possibly partial list of coordinates). -/
def Ahead {ι : Type} [LT ι] (obj : ι → R.C) (a b : R.C → ℝ) : Prop :=
  ∀ i, (∀ j < i, a (obj j) = b (obj j)) → b (obj i) ≤ a (obj i)

/-- Lexicographic maximum with the given priority order. -/
def Priority.Wins (P : Priority R) (K : Set (R.C → ℝ)) (a : R.C → ℝ) : Prop :=
  a ∈ K ∧ ∀ b ∈ K, Ahead P.obj a b

def Wins (K : Set (R.C → ℝ)) (a : R.C → ℝ) : Prop :=
  ∃ P : Priority R, P.Wins K a

/-- Supplemental hypothesis for the ratios theorem. -/
def HasNongeneric (R : Arith) : Prop := ∃ x : Point R, ¬ x.IsGeneric

/-- Degree ratio set. -/
abbrev D (R : Arith) : Set (R.C → ℝ) := ratioSet R.deg

/-- Maximal elements of the degree ratio set. -/
def Maxima (R : Arith) : Set (R.C → ℝ) :=
  {a | Maximal (· ∈ D R) a}

def Nongeneric (a : R.C → ℝ) : Prop :=
  ∃ x : Point R, ¬ x.IsGeneric ∧ x.coord = a

open Filter Topology

/-- Internal hypotheses for the argument. `mobile` from open orbits. -/
structure Scene (R : Arith) : Prop where
  inhabited : HasNongeneric R
  maximal (x y : Point R) : ¬ x.IsGeneric → x ≤ y → x = y
  mem (x : Point R) : ¬ x.IsGeneric → x.coord ∈ D R
  mobile (x : Point R) : ¬ x.IsGeneric →
    ∀ᶠ y in 𝓝 x, ∃ (F : Point R → Point R) (t : R.C → R.C),
      Function.Injective F ∧ F x = y ∧
      (∀ z, ¬ z.IsGeneric → ¬ (F z).IsGeneric) ∧ (∀ z X, F z X = z (t X))

end Priority

/-!
## Ratio geometry: conclusions of fc:orb:ratios
-/

section Geometry

open MeasureTheory

/-- Barycenter on coherent object coordinates. -/
def bar {R : Arith} [MeasurableSpace (Point R)] (μ : Measure (Point R)) : R.C → ℝ :=
  fun X => ∫ x, x.coord X ∂μ

/-- Conclusions for measures, given a measurable structure (use the Borel sets). -/
structure Bary (R : Arith) [MeasurableSpace (Point R)] : Prop where
  integrable (μ : Measure (Point R)) [IsProbabilityMeasure μ] (X : R.C) :
    Integrable (fun x => x.coord X) μ
  max_iff (a : R.C → ℝ) : a ∈ Maxima R ↔
    ∃ μ : Measure (Point R), IsProbabilityMeasure μ ∧ μ.Regular ∧
      μ {generic R} = 0 ∧ bar μ = a
  unique {μ ν : Measure (Point R)} [IsProbabilityMeasure μ] [μ.Regular]
      [IsProbabilityMeasure ν] [ν.Regular] :
    μ {generic R} = 0 → bar μ = bar ν → μ = ν

structure Geometry (R : Arith) : Prop where
  convex : Convex ℝ (D R)
  winner (P : Priority R) : ∃! a, P.Wins (D R) a
  wins_iff (a : R.C → ℝ) : Wins (D R) a ↔ Nongeneric a
  bary [MeasurableSpace (Point R)] [BorelSpace (Point R)] : Bary R
  extreme (a : R.C → ℝ) : a ∈ Maxima R ∧ a ∈ (D R).extremePoints ℝ ↔ Nongeneric a
  extreme' (a : R.C → ℝ) : a ∈ (Maxima R).extremePoints ℝ ↔ Nongeneric a
  square (a : R.C → ℝ) :
    a ∈ Maxima R ∧ (∀ X, a (X ⊗ₒ X) = a X ^ 2) ↔ Nongeneric a

end Geometry

end OAI.NumberTheory.Langlands.FundamentalCurve.Ratios
