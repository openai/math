module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Slope

/-! Pre-exhaustion result. -/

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

lemma Allow.mono {E : (TimeGroup K → ℝ) → ℝ≥0∞} {f g} {x y}
    (h : Allow E f g x) (hy : y ≤ x) : Allow E f g y :=
  (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hy)).trans h

/-- Slope inequality at one width. -/
structure Shelters (l : Label K C) (D : Ports C) (E : (TimeGroup K → ℝ) → ℝ≥0∞)
    (I : Finset ℤ) (A : Amp) (d : ℝ)
    (m : ∀ v, ProbabilityMeasure (Tape (D.e v) K)) : Prop where
  spans (v) : capacity (D.e v) A I < d → Spans l (D.links v) I (m v)
  pays (f g : Profile K) : Reads l.mark f → Reads l.mark g → (f ⊔ g).mass < d →
    ∀ (s : Finset D.Place),
      (∀ v ∈ s, capacity (D.e v) A I < d ∧ Fits (D.e v) A I f ∧ Fits (D.e v) A I g) →
      Allow E f g (∑ v ∈ s, D.wt v * toll (m v) I f g)

def Sheltered (l : Label K C) (D : Ports C) (E : (TimeGroup K → ℝ) → ℝ≥0∞) : Prop :=
  ∀ (I : Finset ℤ) (_ : 1 < I.card) (A : Amp) (n : ℕ), 2 ≤ n →
    ∃ m, Shelters l D E I A n m

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
