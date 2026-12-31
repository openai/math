module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Tape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Plays
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy

/-! Slope-dependent tape laws and final step. -/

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

def rebate (a b : Profile K) : ℝ :=
  a.mass * b.moment + b.mass * a.moment

def Allow (E : (TimeGroup K → ℝ) → ℝ≥0∞) (f g : Profile K) (x : ℝ) : Prop :=
  E (f ⊔ g).signal + E (f ⊓ g).signal + ENNReal.ofReal x ≤
    E f.signal + E g.signal + ENNReal.ofReal (rebate (f - g) (g - f))

def Slope (l : Label K C) (D : Ports C) (E : (TimeGroup K → ℝ) → ℝ≥0∞) : Prop :=
  ∃ m : ∀ v, ProbabilityMeasure (Tape (D.e v) K),
    (∀ v, Spans l (D.links v) Set.univ (m v)) ∧
    ∀ (f g : Profile K), Reads l.mark f → Reads l.mark g →
      ∀ (s : Finset D.Place) (I : D.Place → Finset ℤ),
        Allow E f g (∑ v ∈ s, D.wt v * toll (m v) (I v) f g)

/-- Target of stationarization proof. -/
def Spins : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
    {l : Label K C} {D : Ports C} {E : (TimeGroup K → ℝ) → ℝ≥0∞},
    _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.IsEnergy E → Slope l D E → PlaysMixed l D E

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
