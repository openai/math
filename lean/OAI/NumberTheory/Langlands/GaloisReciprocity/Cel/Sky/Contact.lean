module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Tape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Carousel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mixed

/-! One-place contact result. -/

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

/-- MDS on one epoch wire. -/
structure Slots {S : RankPP Mat} (d : ℝ) (cut : Profile K → S.pred Mat.one) : Prop where
  sup : ∀ f g, cut (f ⊔ g) = cut f ⊔ cut g
  size : ∀ f, d * S.len (cut f) = min d f.mass

/-- Contact lemma setup. -/
structure Lens (l : Label K C) (e A : Amp) (I : Finset ℤ) where
  J : Links C
  card : 1 < I.card
  S : RankPP Mat
  d : ℝ
  pos : 0 < d
  room : capacity e A I < d
  W : Wire K ℤ S d
  t : ℤ
  cut : Profile K → S.pred Mat.one
  slots : Slots d cut
  scalar (f : Profile Unit) : cut (f.pull 1) = W.scalar (.single t f)
  part : ∀ {J a}, W.allows t J a → ∀ P, cut (strip J P a) = W.X t J P a
  V : ℝ → S.Window
  scale : ∀ H, 0 ≤ H → (V H).scale = H
  long : ℝ
  duration : 0 ≤ long
  readable : Readable W t V l J e A I long

def Lens.fee {l : Label K C} {e A I} (L : Lens l e A I) (H : ℝ)
    (f g : Profile K) : ℝ :=
  L.d * (L.V H).bonus (L.cut f) (L.cut g)

/-- Calibration at fixed duration. -/
def Score (l : Label K C) {e : Amp} (A : Amp) (I : Finset ℤ)
    (fee : Profile K → Profile K → ℝ) (m : ProbabilityMeasure (Tape e K)) : Prop :=
  ∀ f g : Profile K, Fits e A I f → Fits e A I g →
    Reads l.mark f → Reads l.mark g → fee f g = toll m I f g

def Contact : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
    {l : Label K C} {e A I} (L : Lens l e A I),
    ∃ m, Spans l L.J I m ∧ ∀ H, L.long ≤ H → Score (e := e) l A I (L.fee H) m

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
