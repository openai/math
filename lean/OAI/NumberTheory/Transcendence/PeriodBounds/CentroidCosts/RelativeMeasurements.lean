module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Relative measurements (specification)

*Arithmetic estimates* App B–C. Generic part; applies both stages (before completion,
after completion), also to amplified spaces.

Basic definitions incl `relative`, `wasserstein` in `Basic`.
The quantile clauses additionally pin down the upper-fraction
calculation (within the strategy in C4).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice

universe u

/-- Lebesgue measure between 0 and 1. -/
def bandLeb : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure bandLeb where
  measure_univ := by simp [bandLeb]

abbrev Fractions : Type := Lp ℝ 2 bandLeb

/-- Integral up to a given fraction. -/
def peak (a : ℝ) : Fractions →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 (measurableSet_Iio (a := a)) (measure_ne_top bandLeb _) 1)

open Classical in
/-- Descending quantile on (0,1), using the strict survival function. -/
def descending (μ : Measure ℝ) (t : ℝ) : ℝ :=
  if t ∈ Ioo (0:ℝ) 1 then sSup {x | t < μ.real (Ioi x)} else 0

section Compare
variable {X : Type*} [Lattice X] [Book X]

open Classical in
/-- Descending quantile of the relative law, as L² vector. -/
def quantile (x y : X) : Fractions :=
  if h : MemLp (descending (relative x y)) 2 bandLeb then h.toLp _ else 0

/-- Interleaving distance. -/
def tightGap (x y : X) : ℝ≥0∞ :=
  ⨅ a : ℝ≥0, ⨅ (_ : Strip x y a), (a : ℝ≥0∞)

variable (X)

/-- Properties of the relative distribution. -/
structure CallReader [MetricSpace X] : Prop where
  formula (x y : X) (s : ℝ) :
    call x y s = vol (x ⊔ shift y (-s)) - vol x
  zero (x y : X) : call x y 0 = gap y x
  shift_example (x : X) (t s : ℝ) : call x (shift x t) s = (t-s)⁺
  convex (x y : X) : ConvexOn ℝ univ (call x y)
  diff (x y : X) (a : ℝ) (ha : 0 ≤ a) :
    (∀ s, call x y s - call x y (s+a) =
      vol (shift x s ⊔ y) - vol (shift x s ⊔ shift y (-a))) ∧
    (∀ s, call x y s - call x y (s+a) ∈ Icc 0 a) ∧
    Antitone fun s => call x y s - call x y (s+a)
  reflect (x y : X) (s : ℝ) : call x y s - call y x (-s) = vol y - vol x - s
  tails {x y : X} {r : ℝ} (h : Strip x y r) (s : ℝ) :
    (r ≤ s → call x y s = 0) ∧
    (s ≤ -r → call x y s = vol y - vol x - s)

  prob (x y : X) : IsProbabilityMeasure (relative x y)
  memLp (x y : X) : MemLp id 2 (relative x y)
  moments (x y : X) :
    Integrable id (relative x y) ∧
    Integrable (fun z => z^2) (relative x y) ∧
    (∫ z, z ∂(relative x y)) = vol y - vol x ∧
    (∫ z, z^2 ∂(relative x y)) = dist x y ^ 2
  integrable_calls (x y : X) (s : ℝ) :
    Integrable (fun z => (z-s)⁺) (relative x y)
  law (x y : X) : curve (relative x y) = call x y
  /-- Uniqueness for probability laws; first absolute moment
  assumption needed neither for bounded laws nor in general.
  Here the curve equality uses mathlib's real integral (which
  would return zero on a nonintegrable input). -/
  unique (x y : X) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    curve μ = call x y → μ = relative x y
  deriv (x y : X) (s : ℝ) :
    HasDerivWithinAt (call x y) (-(relative x y).real (Ioi s)) (Ioi s) s
  reverse (x y : X) : (relative x y).map Neg.neg = relative y x
  scaled (x y : X) (R : ℝ) (h : 0 < R) :
    (relativeScaled x y R : Measure ℝ) = (relative x y).map (· / R) ∧
    ∀ s, curve (relativeScaled x y R) s = call x y (s * R) / R
  tailRMS (x y : X) (s : ℝ) :
    Integrable (fun z => (z - s)⁺ ^ 2) (relative x y) ∧
    (∫ z, (z - s)⁺ ^ 2 ∂(relative x y)) = tail x y s ^ 2

  weak : Continuous (fun p : X × X => relativeP p.1 p.2)
  quadratic (x y : X) :
    Tendsto (fun p : X × X => wasserstein (relative p.1 p.2) (relative x y))
      (𝓝 (x,y)) (𝓝 0)

  joint (x y z w : X) :
    dist (x ⊔ y) (z ⊔ w) ^ 2 + dist (x ⊓ y) (z ⊓ w) ^ 2 ≤
      dist x z ^ 2 + dist y w ^ 2

/-- Interleaving, continuity and clipping. -/
structure RadiiReader [MetricSpace X] : Prop where
  bound (x y : X) (r : ℝ) :
    Strip x y r ↔ shift y (-r) ≤ x ∧ x ≤ shift y r
  both {x y o : X} {r s : ℝ} : Strip x o r → Strip y o s → Strip x y (r+s)
  support (x y : X) (r : ℝ) :
    (∀ᵐ z ∂(relative x y), |z| ≤ r) ↔ Strip x y r
  essential (x y : X) :
    tightGap x y = essSup (fun z => ENNReal.ofReal |z|) (relative x y)
  toll (x y : X) (r : ℝ≥0) :
    tightGap x y ≤ (r : ℝ≥0∞) ↔ Strip x y r
  symmetry (x y : X) : tightGap x y = tightGap y x
  separation (x y : X) : tightGap x y = 0 ↔ x = y
  triangle (x y z : X) : tightGap x z ≤ tightGap x y + tightGap y z

  abs_value (x y : X) : (∫ z, |z| ∂(relative x y)) = gap x y + gap y x
  first (x y : X) : (∫ z, |z| ∂(relative x y)) ≤ dist x y
  second {x y o : X} {r : ℝ} (hx : Strip x o r) (hy : Strip y o r) :
    dist x y ^ 2 ≤ 2*r * ∫ z, |z| ∂(relative x y)

  order : IsClosed {p : X × X | p.1 ≤ p.2}
  order_call (x y : X) : x ≤ y ↔ call y x 0 = 0
  calls : Continuous (fun p : X × X × ℝ => call p.1 p.2.1 p.2.2)
  joins : Continuous (fun p : X × X => p.1 ⊔ p.2)
  meets : Continuous (fun p : X × X => p.1 ⊓ p.2)
  gap_positive (x y : X) : 0 ≤ gap x y
  gap_joint (x y z w : X) :
    gap (x ⊔ y) (z ⊔ w) + gap (x ⊓ y) (z ⊓ w) ≤ gap x z + gap y w

  grows (x o : X) : Tendsto (clip x o) atTop (𝓝 x)
  clipped (x o : X) {r : ℝ} : 0 ≤ r → Strip (clip x o r) o r
  clipping {x o : X} {r : ℝ} (hx : Strip x o r) :
    Tendsto (fun y => clip y o r) (𝓝 x) (𝓝 x) ∧
      Tendsto (fun y => dist y (clip y o r)) (𝓝 x) (𝓝 0)
  clip_RMS (x o : X) (r : ℝ) (hr : 0 ≤ r) :
    (∫ z, (|z| - r)⁺ ^ 2 ∂(relative o x)) = dist x (clip x o r) ^ 2

/-- The upper fraction ingredients. -/
structure QuantileReader [MetricSpace X] : Prop where
  repr (x y : X) :
    quantile x y =ᵐ[bandLeb] descending (relative x y)
  order (x y : X) : AntitoneOn (descending (relative x y)) (Ioo 0 1)
  map (x y : X) :
    MeasurePreserving (descending (relative x y)) bandLeb (relative x y)
  norm (x y : X) : ‖quantile x y‖ = dist x y
  continuous : Continuous (fun p : X × X => quantile p.1 p.2)
  integral (p : Fractions) {a : ℝ} (ha : a ∈ Icc 0 1) :
    peak a p = ∫ t in Ioo 0 a, p t
  peak_min (x y : X) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    IsLeast (range fun s => a * s + call x y s) (peak a (quantile x y))
  peak_inf (x y : X) {a : ℝ} (ha : a ∈ Ioo 0 1) :
    peak a (quantile x y) = ⨅ s, a * s + call x y s
  peak_one (x y : X) : peak 1 (quantile x y) = vol y - vol x
  majorize (x y : X) (p : Fractions)
    (h : ∀ a ∈ Ioo (0:ℝ) 1, peak a (quantile x y) ≤ peak a p)
    (h1 : peak 1 (quantile x y) = peak 1 p) :
    ‖quantile x y‖ ^ 2 ≤ ⟪quantile x y, p⟫

end Compare

/-- *Arithmetic estimates* B.5, B.9 and surrounding results, generic metric part. -/
def LawClaim : Prop :=
  ∀ (X : Type u) [Lattice X] [Book X] [MetricSpace X] [Priced X],
    CallReader X ∧ RadiiReader X ∧ QuantileReader X

end OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts
