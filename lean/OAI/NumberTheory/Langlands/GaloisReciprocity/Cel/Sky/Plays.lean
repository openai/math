module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Ports
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mixed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Stationary laws and output. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky

open MeasureTheory.Langlands
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]

def shift (i : ℤ) (x : ℤ → K) : ℤ → K := fun j => x (i+j)

structure Plays (l : Label K C) (J : Links C) (m : ProbabilityMeasure (ℤ → K)) : Prop where
  marginal (i : ℤ) : m.toMeasure.map (fun x => x i) = haarProb K
  links (i : ℤ) (j : ℕ+) : ∀ᵐ x ∂(m : Measure (ℤ → K)),
    (l.mark (x i), l.mark (x (i+j))) ∈ J.edge j
  invariant (i : ℤ) : m.toMeasure.map (shift i) = m

def pairMap (j : ℕ+) (x : ℤ → K) : K × K := (x 0, x j)

def mix (D : Ports C) (m : D.Place → ProbabilityMeasure (ℤ → K))
    (q : Quarters) : Measure (K × K) :=
  if q.1 ∈ D.omitted then (haarProb K).prod (haarProb K)
  else ∑ v ∈ D.above q.1, ENNReal.ofReal (D.wt v) • (m v).toMeasure.map (pairMap q.2)

/-- Stationary laws with constraints, certifying Mixed. -/
def PlaysMixed (l : Label K C) (D : Ports C) (E : (TimeGroup K → ℝ) → ℝ≥0∞) : Prop :=
  ∃ m : D.Place → ProbabilityMeasure (ℤ → K),
    (∀ v, Plays l (D.links v) (m v)) ∧ Mixed l.mark E D.omitted (mix D m)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
