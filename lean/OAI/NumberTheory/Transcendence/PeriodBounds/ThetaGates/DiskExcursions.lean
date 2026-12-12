module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneLabels
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.RadialValues
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.HarmonicMeasure
public import Mathlib.Topology.Covering.Basic

/-!
# Disk excursions

Vocabulary of disks with specified exit distribution, also basic
specifications on outer truncations.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory

abbrev Basis := Plane ℝ ≃L[ℝ] ℂ

def perforate (Ω : Set ℂ) (p : Plane ℤ → ℂ) (r : ℝ) : Set ℂ :=
  {z ∈ Ω | ∀ n, r < dist z (p n)}

def holeRadius (C k : ℝ) : ℝ := Real.exp (-C * k)

/-- A disk realizing harmonic measure, i.e. Brownian exit distribution; constant version
outside (incl. on holes). -/
structure Excursion (s : Set ℂ) (z : ℂ) (f : ℂ → ℂ) (b : Circle → ℂ) : Prop where
  trace : Trace f b
  holo : DifferentiableOn ℂ f (ball 0 1)
  center : f 0 = z
  measurable : AEMeasurable b OAI.Analysis.Harmonic.circleMeasure
  law : z ∈ s → HasLaw s z (circleMeasure.map b)
  outside : z ∉ s → ∀ᵐ ζ ∂OAI.Analysis.Harmonic.circleMeasure, b ζ = z

structure ChartDisk (s : Set ℂ) (z : ℂ) (f : ℂ → ℂ) : Prop where
  center : f 0 = z
  holo : DifferentiableOn ℂ f (ball 0 1)
  maps : MapsTo f (ball 0 1) s
  cover : IsCoveringMap (maps.restrict _ _ _)

def Parallel (L : Plane ℝ → ℂ) (Ω : Set ℂ) : Prop :=
  ∃ a : Plane ℝ, ∃ n : ℕ,
    Ω = L '' {v | ∀ i, v i ∈ Ioo (a i) (a i + n)}

class Sail : Prop where
  chart {s} (hs : ExteriorBallDomain s) {z} (hz : z ∈ s) :
    ∃ f, ChartDisk s z f
  chart_exit {s} (hs : ExteriorBallDomain s) {z f} (hf : ChartDisk s z f) :
    ∃ b, Excursion s z f b
  truncate (C B : ℝ) (hC : 0 < C) :
    ∀ᶠ k in atTop, ∀ L : Basis, ‖L.symm.toContinuousLinearMap‖ ≤ B →
    ∀ (R : ℝ) (u : ℂ),
      ∃ Ω, Parallel L Ω ∧ ball 0 R ⊆ Ω ∧ IsOpen Ω ∧
        Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
        ∀ z ∈ frontier Ω, ∀ n, holeRadius C k < dist z (u + L (inc n))
  disk (s : Set ℂ) (hs : ExteriorBallDomain s) (z) :
    ∃ f b, Excursion s z f b ∧
      (z ∈ s → MapsTo f (ball 0 1) s) ∧
      (z ∉ s → f = fun _ => z)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
