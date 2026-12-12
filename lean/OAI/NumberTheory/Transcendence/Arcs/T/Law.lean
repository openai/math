module

public import OAI.NumberTheory.Transcendence.Arcs.Twists
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Expanding arcs: equidistribution statements

Discrepancy is specified directly as uniform bounds for real-valued
test functions, with product metric the maximum. We also assert weak
convergence, specified in terms of all bounded continuous functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.T

open SL2 Set Filter MeasureTheory Topology

/-- Uniform probability on an interval. -/
def uniform (I : Set ℝ) : Measure ℝ := (volume I)⁻¹ • volume.restrict I

/-- The intervals in the theorem (arbitrary endpoint conventions). -/
def IntervalOK (I : Set ℝ) : Prop :=
  ∃ a b, a < b ∧ Ioo a b ⊆ I ∧ I ⊆ Icc a b

/-- The stretch by a positive factor. Only positive factors are relevant. -/
def expand (R : ℝ) : G :=
  if h : 0 < R then Matrix.SpecialLinearGroup.diag2 R h.ne' else 1

section

variable {X : Type} [MeasurableSpace X] [MulAction G X]

def sample (R : ℝ) (y : X) (a : ℝ → G) (s : ℝ) : ℝ × X :=
  (s, (expand R * a s) • y)

def sampleLaw (R : ℝ) (y : X) (a : ℝ → G) (I : Set ℝ) : Measure (ℝ × X) :=
  Measure.map (sample R y a) (uniform I)

/-- Tests for discrepancy against the maximum product metric. -/
def IsTest (d : X → X → ℝ) (f : ℝ × X → ℝ) : Prop :=
  (∀ t, |f t| ≤ 1) ∧ ∀ s t, |f s - f t| ≤ max |s.1-t.1| (d s.2 t.2)

variable [TopologicalSpace X]

structure Convergence (y : X) (a : ℝ → G) (μ : Measure X) (I : Set ℝ) : Prop where
  continuous (R) : Continuous (sample R y a)
  sample_probability (R) : IsProbabilityMeasure (sampleLaw R y a I)
  limit_probability : IsProbabilityMeasure ((uniform I).prod μ)
  tendsto (f : BoundedContinuousFunction (ℝ × X) ℝ) :
    Tendsto (fun R => ∫ z, f z ∂sampleLaw R y a I) atTop
      (𝓝 (∫ z, f z ∂(uniform I).prod μ))

structure PowerSaving (d : X → X → ℝ)
    (y : X) (a : ℝ → G) (μ : Measure X) (I : Set ℝ) : Prop where
  convergence : Convergence y a μ I
  discrepancy :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∀ᶠ R in atTop,
      ∀ f, IsTest d f →
        |(∫ z, f z ∂sampleLaw R y a I) - (∫ z, f z ∂(uniform I).prod μ)| ≤ K * R ^ (-δ)

def ArcsLaw (d : X → X → ℝ) (y : X) (μ : Measure X) : Prop :=
  ∀ (a : ℝ → G), (a = rot ∨ a = hor) →
    ∀ I, IntervalOK I → PowerSaving d y a μ I

end

/-- Maximum of finitely many distances; also handles the empty case. -/
def maxDist {I : Type} [Fintype I] {X : I → Type} (d : ∀ i, X i → X i → ℝ)
    (x y : ∀ i, X i) : ℝ :=
  sSup (insert 0 (range fun i => d i (x i) (y i)))

end OAI.NumberTheory.Transcendence.Arcs.T
