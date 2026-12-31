module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The pressure and the measurements claimed of an array program

Manuscript `force:length`, `force:env`, `force:tail`;
`force:unary` and `force:growing`.
This file is about mere numbers. It defines output properties of pressure using
the supplied normalized lengths, notably the lengths on *sums*, and relative to
a second series for measuring displacement. It's important that for the application
these numbers measure the actual gaps intended.

Width units are fixed. The caller may prescribe a growing width W for a larger-windows
clause, arranging for execution with duration sufficient for these widths as well as
fixed ones. Microscopic limit taken along ultrafilters (we use a plain Filter here).

Definitions:
* `Assay`: numbers supplied, before microscopic limit over index i.
* `arrays`: fixed-tier fixed-budget sample arrays; ordered pointwise by inclusion.
* `Reading`: individual evaluation or mean.
* `pressure` of a price schedule.
* `Regular`, `Relative`, `Rank`, `Energy`, `Upper`, `Saturates`, `Grows`:
  properties asserted.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Filter MeasureTheory
open scoped Topology

variable {I : Type}

abbrev ArrayPose (X : I → Type) := Σ i, X i
abbrev Price (X : I → Type) := ArrayPose X → ℝ
abbrev Sample (X : I → Type) := ∀ i, Finset (X i)

/-- Measure lengths at an evaluation or in mean. -/
inductive Reading (Ω : Type*)
| eval (e : Ω)
| total

/-- Input normalized lengths `total` on finite samples:
at index i measure above o the joint offers at given prices on that sample.
`gap b c u` is length relative to the second schedule's system of
the first schedule's system lowered by u, on the same sample (for u ≥ 0).
Also specifies domain (tier), budget units and larger-window width W. -/
structure Assay (X : I → Type) (Ω : Type*) [MeasurableSpace Ω] where
  prob : Measure Ω
  tier : ℕ → Set (ArrayPose X)
  mass : I → ℝ
  unit : I → ℝ
  total : Price X → Sample X → I → Ω → ℝ
  gap : Price X → Price X → ℝ → Sample X → I → Ω → ℝ
  W : I → ℝ

namespace Assay

variable {X : I → Type} {Ω : Type*} [MeasurableSpace Ω]
  (A : Assay X Ω) (F : Filter I) (R : I → Reading Ω)

def read (R : Reading Ω) (f : Ω → ℝ) : ℝ :=
  match R with
  | .eval e => f e
  | .total => ∫ e, f e ∂A.prob

def arrays : Set (Sample X) :=
  {a | ∃ n K, ∀ᶠ i in F,
    (∀ x ∈ a i, ⟨i,x⟩ ∈ A.tier n) ∧ (a i).card * A.mass i ≤ K * A.unit i}

abbrev mixed (b c : Price X) (u : ℝ) : Price X :=
  fun x => max (c x) (b x - u)

/-- The pressure above o for a schedule. -/
def pressure (b : Price X) : ℝ :=
  ⨆ a : A.arrays F, limUnder F (fun i => A.read (R i) (A.total b a i))

def difference (b c : Price X) (u : ℝ) : ℝ :=
  A.pressure F R (mixed b c u) - A.pressure F R c

/-- Both limits exist, with stated value, taken in order. -/
structure Measures (y : Sample X → I → Ω → ℝ) (d : ℝ) : Prop where
  integrable (a : A.arrays F) : ∀ᶠ i in F, Integrable (y a i) A.prob
  array (a : A.arrays F) :
    Tendsto (fun i => A.read (R i) (y a i)) F (𝓝 (limUnder F fun i => A.read (R i) (y a i)))
  directed :
    Tendsto (fun a : A.arrays F => limUnder F fun i => A.read (R i) (y a i)) atTop (𝓝 d)

/-- Nonvacuity for the directed limit and supremum, and positivity. -/
structure Sound : Prop where
  probability : IsProbabilityMeasure A.prob
  mono : Monotone A.tier
  mass_pos (i : I) : 0 < A.mass i
  unit_pos (i : I) : 0 < A.unit i
  ne : (A.arrays F).Nonempty
  directed : (atTop : Filter (A.arrays F)).NeBot

structure Regular (b : Price X) : Prop where
  measures : A.Measures F R (A.total b) (A.pressure F R b)
  upper (a : A.arrays F) :
    (limUnder F fun i => A.read (R i) (A.total b a i)) ≤ A.pressure F R b

/-- For lowering offsets `u ≥ 0` the pressure difference
really measures the indicated relative length. -/
structure Relative (b c : Price X) : Prop where
  regular₁ : A.Regular F R b
  regular₂ : A.Regular F R c
  regular (u : ℝ) : A.Regular F R (mixed b c u)
  measures (u : ℝ) (hu : 0 ≤ u) : A.Measures F R (A.gap b c u) (A.difference F R b c u)

/-- Positive displacement rank (and any left secant) bounded by d.
With s the shift (towards *larger*), take the derivative from below
at s = −u, measuring relative length. -/
def Rank (b c : Price X) (u d : ℝ) : Prop :=
  let f (s : ℝ) := A.difference F R b c (-s)
  (∃ r ≤ d, HasDerivWithinAt f r (Set.Iio (-u)) (-u)) ∧
  ∀ t, 0 < t → f (-u) - f (-u-t) ≤ t * d

/-- From lower prices to higher prices: the energy bound,
and the zero reverse gap and quotient length identifications. -/
structure Energy (lo hi : Price X) (d : ℝ) : Prop where
  pressure : A.pressure F R hi - A.pressure F R lo ≤ d
  inclusion : A.difference F R lo hi 0 = 0
  quotient : A.difference F R hi lo 0 = A.pressure F R hi - A.pressure F R lo

/-- Upper bound for left slope, here of absolute pressure at constant prices. -/
def Upper (d : ℝ) : Prop :=
  let f (t : ℝ) := A.pressure F R (fun _ => t)
  ∀ c, A.Regular F R (fun _ => c) ∧
    ∃ r ≤ d, HasDerivWithinAt f r (Set.Iio c) c

/-- Formula on positive constants, including the pressure itself. -/
def Saturates (d : ℝ) : Prop :=
  let f (t : ℝ) := A.pressure F R (fun _ => t)
  ∀ c, 0 < c → A.Regular F R (fun _ => c) ∧
    f c = c * d ∧ HasDerivAt f d c

/-- A particular array works through the larger-width range:
asymptotic normalized length lower bound `h * d` for `h ≥ c`. -/
def Hits (a : Sample X) (c d : ℝ) : Prop :=
  a ∈ A.arrays F ∧
  ∀ᶠ i in F, ∀ h ∈ Set.Icc c (A.W i),
    Integrable (A.total (fun _ => h) a i) A.prob ∧
    ∀ R, h * d ≤ A.read R (A.total (fun _ => h) a i)

/-- One fixed-budget array captures from a fixed positive height
through larger widths (up to W, which can itself grow with the index),
simultaneously for all readings, including mean. -/
def Grows (d : ℝ) : Prop :=
  ∀ c, 0 < c → ∀ ε > 0, ∃ a, A.Hits F a c (d - ε)

end Assay

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
