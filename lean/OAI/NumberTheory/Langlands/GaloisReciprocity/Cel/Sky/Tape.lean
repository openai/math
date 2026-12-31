module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.FieldCore
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Law on legs with slope-offset. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {X : Type} {e : Amp}

/-- Offset and label sequence. -/
abbrev Tape (e : Amp) (X : Type) := Level e × (ℤ → X)

/-- Slope and label on leg i. -/
def lane (i : ℤ) (t : Tape e X) : TimeGroup X :=
  (ofAdd (tick e i t.1.val), t.2 i)

variable (K) in
def tube (s : Set ℝ) : Set (TimeGroup K) :=
  (toAdd ⁻¹' s) ×ˢ Set.univ

variable (K) in
def laneLaw (e : Amp) (i : ℤ) : Measure (TimeGroup K) :=
  ENNReal.ofReal e.val⁻¹ • (kappa K).restrict (tube K (band e i))

/-- Links and marginals hold across the given legs. -/
structure Spans (l : Label K C) (J : Links C) (s : Set ℤ)
    (m : ProbabilityMeasure (Tape e K)) : Prop where
  lane_eq : ∀ i ∈ s, m.toMeasure.map (lane i) = laneLaw K e i
  links : ∀ i ∈ s, ∀ j : ℕ+, i+j ∈ s →
    ∀ᵐ t ∂m.toMeasure, (l.mark (t.2 i), l.mark (t.2 (i+j))) ∈ J.edge j

variable [MeasurableSpace X]

def duet (m : ProbabilityMeasure (Tape e X)) (i j : ℤ) (d : ℝ → ℝ)
    (f g : TimeGroup X → ℝ) : ℝ :=
  e.val * ∫ t, d t.1.val * f (lane i t) * g (lane j t) ∂m.toMeasure

def choir (m : ProbabilityMeasure (Tape e X)) (I : Finset ℤ)
    (f g : TimeGroup X → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, duet m i j (contact e i j) f g

/-- Tape prediction of bonus. -/
def toll (m : ProbabilityMeasure (Tape e K)) (I : Finset ℤ)
    (f g : Profile K) : ℝ :=
  choir m I (f - g : Profile K) (g - f : Profile K)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
