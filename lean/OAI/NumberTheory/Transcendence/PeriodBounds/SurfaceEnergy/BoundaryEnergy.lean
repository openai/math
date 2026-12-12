module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Filling the bath: boundary fees

Vocabulary for complex interpolation/cost (§C of *Arithmetic estimates*).
Uses the interpolation language `CAT.W` of PeriodRelations; inspired also
by the perforator work in IteratedPeriods. Costs come in three levels:

* `fee` -- hole energy. Here characterized via first variation.
* `cost` -- closed-surface energy. A priori an envelope, with an
  explicit osc² penalty on a disk surrounding each sample disk.
* Local energy from a choice of primitive (in later files).

Typically the target X is nonempty complete CAT(0) with W-disk
structure; `PureSpace X` asserts solvability on surfaces with holes,
with good fees. Only this last part is in the class.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

section
variable {X : Type*} [PseudoMetricSpace X]

/-- Locally Lipschitz (on surface S). -/
def Lip (f : S → X) : Prop :=
  ∀ t : Tile S, LocallyLipschitzOn t.source (f ∘ t)

/-- Locally Hölder. -/
def Hold (f : S → X) : Prop :=
  ∀ (t : Tile S) (z : ℂ), z ∈ t.source →
    ∃ C r : ℝ≥0, 0 < r ∧ ∃ D ∈ 𝓝 z, HolderOnWith C r (f ∘ t) D

end

section
variable {X : Type*} [MetricSpace X] [WSpace X]

/-- Use on open `s`. -/
def WeakHarmonic (f : S → X) (s : Set S) : Prop :=
  ∀ t : Tile S, WHolo (f ∘ t) (t.source ∩ t ⁻¹' s)

end

structure Port (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] where
  tile : Tile S
  level : ℝ

namespace Port

def add (p : Port S) (s : ℝ) : Port S := ⟨p.tile, p.level + s⟩

def radius (p : Port S) : ℝ := Real.exp p.level

def disk (p : Port S) : Set S := p.tile '' closedBall 0 p.radius

def sound (p : Port S) : Prop := closedBall 0 p.radius ⊆ p.tile.source

def read (p : Port S) (s : ℝ) (z : Circle) : S :=
  p.tile ((p.add s).radius * (z : ℂ))

def center (p : Port S) : S := p.tile 0

end Port

structure Legal (P : ι → Port S) : Prop where
  sound (i : ι) : (P i).sound
  disjoint ⦃i j : ι⦄ (h : i ≠ j) : Disjoint (P i).disk (P j).disk

def ocean (P : ι → Port S) : Set S := (⋃ i, (P i).disk)ᶜ

/-- Every component has some data. Needed e.g. for uniqueness. -/
def Loaded (P : ι → Port S) : Prop :=
  ∀ x : S, ∃ i, (P i).center ∈ connectedComponent x

def puff (P : ι → Port S) (s : ℝ) : ι → Port S := fun i => (P i).add s

open Classical in
def swell (P : ι → Port S) (i : ι) (s : ℝ) : ι → Port S :=
  Function.update P i ((P i).add s)

section

variable {X : Type*} [MetricSpace X]

section
variable [WSpace X]

structure Filled (P : ι → Port S) (a : ι → X) (u : S → X) : Prop where
  continuous : Continuous u
  eq (i : ι) : EqOn u (fun _ => a i) (P i).disk
  weakHarmonic : WeakHarmonic u (ocean P)

/-- Solution (when it exists), filled constantly inside each hole.
May be unspecified on components without holes. -/
def fill [Nonempty X] (P : ι → Port S) (a : ι → X) : S → X :=
  Classical.epsilon (Filled P a)

end

/-- Normal speed in the hole parametrization, at boundary value x. -/
def speed (u : S → X) (p : Port S) (x : X) (z : Circle) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun s => dist x (u (p.read s z)) / s

variable [Space X]

/-- Clamped chord parameter. -/
def step (t : ℝ) : I := Set.projIcc 0 1 zero_le_one t

/-- Pairing of inward velocity with velocity towards y, at boundary value x. -/
def force (u : S → X) (p : Port S) (x y : X) (z : Circle) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun s =>
    let b := chord x y (step s)
    let q := u (p.read s z)
    (dist x q ^ 2 + dist x b ^ 2 - dist b q ^ 2) / (2 * s ^ 2)

def flux (u : S → X) (p : Port S) (x y : X) : ℝ :=
  2 * Real.pi * ∫ z, force u p x y z ∂OAI.Analysis.Harmonic.circleMeasure

variable [WSpace X]

/-- Characterization by first variation (fixing constants). -/
structure Rate (P : ι → Port S) (J : (ι → X) → ℝ) : Prop where
  const (x : X) : J (fun _ => x) = 0
  value (a b : ι → X) {u : S → X} (hu : Filled P a u) :
    HasDerivWithinAt (fun t => J (fun i => chord (a i) (b i) (step t)))
      (-(∑' i, flux u (P i) (a i) (b i))) (Ici 0) 0

/-- Canonical fee. -/
def fee (P : ι → Port S) : (ι → X) → ℝ :=
  Classical.epsilon (Rate P)

/-- Laws at some tuple of ports. -/
structure Rates (P : ι → Port S) (J : (ι → Port S) → (ι → X) → ℝ) : Prop
    extends Rate P (J P) where
  solve (a : ι → X) : ∃ u, Filled P a u
  average (a : ι → C(Circle, X)) :
    J P (fun i => wCenter (a i)) ≤ ∫ z, J P (fun i => a i z) ∂OAI.Analysis.Harmonic.circleMeasure
  radius (i : ι) (a : ι → X) {u : S → X} (hu : Filled P a u) :
    HasDerivAt (fun t => J (swell P i t) a)
      (Real.pi * ∫ z, speed u (P i) (a i) z ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure) 0
  box (a : ι → X) (r s : ι → ℝ) (hr : r ≤ 0) (hs : s ≤ 0) (t : I) :
    J (fun i => (P i).add ((1 - (t : ℝ)) * r i + t * s i)) a ≤
      (1 - (t : ℝ)) * J (fun i => (P i).add (r i)) a + t * J (fun i => (P i).add (s i)) a

end

class PureSpace (X : Type*) [MetricSpace X] [WSpace X] [Space X] : Prop where
  rates [Nonempty X] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [CompactSpace S] {ι : Type} [Finite ι] {P : ι → Port S} (h : Legal P) :
    Rates P (fee (X := X))

variable {X : Type*} [MetricSpace X]

def sample (P : ι → Port S) (f : S → X) : ι → X := fun i => f (P i).center

def penalty (P : ι → Port S) (f : S → X) : ℝ :=
  (Real.pi / Real.log 2) *
    ∑' i, Metric.diam (f '' ((P i).add (Real.log 16)).disk) ^ 2

variable [WSpace X] [Space X]

/-- Cost for Hölder fields on closed surfaces. -/
def cost (f : S → X) : ℝ≥0∞ :=
  ⨆ (ι : Type) (_ : Finite ι) (P : ι → Port S) (_ : Legal (puff P (Real.log 16))),
    ENNReal.ofReal (fee P (sample P f) - penalty P f)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
