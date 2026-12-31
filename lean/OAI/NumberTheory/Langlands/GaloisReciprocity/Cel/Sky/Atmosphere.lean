module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Carousel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Plays
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Result

/-! Main field-to-mixed targets (Paper 8). -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {M : WordKit}

/-- Existence of stabilization and processes giving Mixed. -/
def Atmosphere (B : Input K ℤ M) (l : Label K C) (D : Ports C) : Prop :=
  ∃ A : Station K ℤ M, Expansion B A ∧ A.MDS ∧
    ∃ (P : Station.Plan ℝ) (L : WordKit) (B' : Station K ℝ L) (T : L.Stabilization),
      Nonempty (A.Run P B') ∧ B'.MDS ∧ B'.Indisc T ∧
      ∃ h E, B'.Formula T h E ∧ PlaysMixed l D E

/-- Applies in fact to any stabilization choices as in P1. -/
def AllWeather (B : Input K ℤ M) (l : Label K C) (D : Ports C) : Prop :=
  ∀ (A : Station K ℤ M), Expansion B A → A.MDS →
    ∀ {ι : Type} [LinearOrder ι] [Nonempty ι] {P : Station.Plan ι} {L : WordKit}
      {B' : Station K ι L} {T : L.Stabilization} {h E},
      A.Run P B' → B'.MDS → B'.Formula T h E → PlaysMixed l D E

def FieldTarget : Prop := ∀ {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
    {M : WordKit} {B : Input K ℤ M} {l : Label K C} {D : Ports C},
    Carousel B l D → Atmosphere B l D ∧ AllWeather B l D

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
