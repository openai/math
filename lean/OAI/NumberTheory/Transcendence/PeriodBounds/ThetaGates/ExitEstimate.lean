module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles
public import Mathlib.Probability.BrownianMotion.Basic

/-!
# DiskExit estimate

Specifications including actual Brownian motion, on path space, plus
voyages, Dirichlet problem, etc.

Main statement: `ExitEstimate` (*Arithmetic estimates* Lemma F.10 and setup).
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory
open scoped NNReal

namespace Wiener

/-- Path space for one real coordinate. -/
abbrev Axis := C(ℝ≥0, ℝ)

scoped instance : MeasurableSpace Axis := borel _
scoped instance : BorelSpace Axis := ⟨rfl⟩

def Law (P : Measure Axis) : Prop :=
  ProbabilityTheory.IsBrownianReal (fun t (ω : Axis) => ω t) P

abbrev Paths := Axis × Axis

def move (z : ℂ) (ω : Paths) (t : ℝ≥0) : ℂ := z + ⟨ω.1 t, ω.2 t⟩

def stop (s : Set ℂ) (z : ℂ) (ω : Paths) : ℝ≥0 :=
  sInf {t | move z ω t ∉ s}

def landing (s : Set ℂ) (z : ℂ) (ω : Paths) : ℂ :=
  move z ω (stop s z ω)

def maximum (s : Set ℂ) (z : ℂ) (ω : Paths) : ℝ :=
  sSup ((fun t => dist (move z ω t) z) '' Iic (stop s z ω))

end Wiener

open Wiener

/-- Brownian clauses of *Arithmetic estimates* Lemma F.10; combine with `Sail` for disk realization.
No disjointness or boundary separation hypothesis on holes is needed. -/
class Brownian : Prop where
  exists_law : ∃! P, Law P
  prob {P} (h : Law P) : IsProbabilityMeasure P
  first_exit (s) (hs : IsOpen s) (hb : Bornology.IsBounded s) (z) {P} (h : Law P) :
    ∀ᵐ ω ∂P.prod P,
      move z ω 0 = z ∧
      IsLeast {t | move z ω t ∉ s} (stop s z ω) ∧
      IsGreatest ((fun t => dist (move z ω t) z) '' Iic (stop s z ω)) (maximum s z ω)

  measurable (s) (hs : IsOpen s) (z) :
    Measurable (stop s z) ∧ Measurable (landing s z) ∧ Measurable (maximum s z)
  harmonic {s} (hs : IsOpen s) (hb : Bornology.IsBounded s)
      {z} (hz : z ∈ s) {P} (h : Law P) :
    HasLaw s z ((P.prod P).map (landing s z))
  exit_law {s} (hs : ExteriorBallDomain s) {z f b} (he : Excursion s z f b) {P} (h : Law P) :
    (P.prod P).map (landing s z) = circleMeasure.map b
  tail (C B : ℝ) (hC : 0 < C) :
    ∃ C₁ C₂ c : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧
    ∀ k : ℝ, 1 ≤ k → ∀ (L : Basis), ‖L.toContinuousLinearMap‖ ≤ B →
    ∀ Ω : Set ℂ, IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
    ∀ u : ℂ,
      let s := perforate Ω (fun n => u + L (inc n)) (holeRadius C k)
      ExteriorBallDomain s ∧
      ∀ (z : ℂ) {P}, Law P → ∀ (A : ℝ), 1 ≤ A →
        (P.prod P).real {ω | C₁ * A * Real.sqrt k < maximum s z ω} ≤
        C₂ * Real.exp (-c * A)

/-- Lemma F.10 and excursion setup in §§F6,F11. -/
def ExitEstimate : Prop := Perron ∧ Sail ∧ Brownian ∧ LatticeExcursions ∧ LatticeExitEstimate

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
