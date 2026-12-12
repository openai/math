module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Rotor averages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.CAT Matrix MeasureTheory SurfaceEnergy

/-- Averaging pin (probability Haar measure on the compact group). -/
def FourierArray {G X : Type*} [Group G] [TopologicalSpace G]
    [MetricSpace X] (s : Set X) (x : X) (f : G → X) : Prop :=
  letI := borel G
  CompactSpace G ∧ Continuous f ∧
  (∃ μ : Measure G, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ) ∧
  ∀ (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    (∀ y, Integrable (fun g => dist (f g) y ^ 2) μ) ∧
    IsL1 μ f ∧ bary μ f = project s x

class ProjectionAverages : Prop where
  real [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : StateSpace A t ι) (n : ℕ) :
    FourierArray (fixedSet (realPrefixActions ι) n) x
      (fun g : unitaryGroup (StateBlocks n) ℝ => spin 0 n (mixMatrix ι g.val) x)
  complex [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      (x : StateSpace A t (ι × Bool)) (n : ℕ) :
    FourierArray (fixedSet (complexPrefixActions ι) n) x
      (fun g : unitaryGroup (StateBlocks n) ℂ => spin 0 n (complexMix ι g.val) x)

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
