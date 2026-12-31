module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Contact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-! Ordinary windows attached to a station. -/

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
  {ι : Type} [LinearOrder ι] {M : WordKit}
  {B : Input K ℤ M} {l : Label K C} {D : Ports C}
  {A : Amp} {I : Finset ℤ} {n : ℕ}

def single (X : Station K ι M) (i : ι) (n : ℕ) (f : Profile K) :=
  X.slot n (.single i f)

lemma single_slots {X : Station K ι M} (h : X.MDS) (i : ι) (n : ℕ) :
    Slots (stationSize n) (single X i n) where
  sup f g := by
    unfold single
    rw [← h.sup]; congr 1
    ext j : 1
    simp only [Finsupp.sup_apply, Finsupp.single_apply]
    split <;> simp
  size f := by unfold single; rw [h.len, MP.mass_single]

def bill (X : Station K ι M) (i : ι) (n : ℕ) (W : M.Window)
    (f g : Profile K) : ℝ :=
  stationSize n * (W (stationWord n)).bonus (single X i n f) (single X i n g)

structure Cloud (l : Label K C) (D : Ports C) (X : Station K ι M)
    (I : Finset ℤ) (A : Amp) (n : ℕ) (i : ι)
    (W : D.Place → M.Window)
    (m : ∀ v, ProbabilityMeasure (Tape (D.e v) K)) : Prop where
  pays (s : Finset D.Place) :
    (X.gauge i).Pays (fun v : s => D.wt v) (fun v => W v)
  law (v) : capacity (D.e v) A I < stationSize n →
    Spans l (D.links v) I (m v) ∧ Score l A I (bill X i n (W v)) (m v)

/-- Ordinary windows of fixed durations charging tape laws in all gauges. -/
def Clouds (l : Label K C) (D : Ports C) (X : Station K ι M)
    (I : Finset ℤ) (A : Amp) (n : ℕ) : Prop :=
  ∃ H : D.Place → ℝ, ∀ i, ∃ W m, Cloud l D X I A n i W m ∧ ∀ v, (W v).scale = H v

set_option backward.isDefEq.respectTransparency.types false in
lemma Carousel.clouds {X : Station K ℤ M} (Y : Carousel B l D)
    (b : Expansion B X) (h : X.MDS) (hc : Contact) (hI : 1 < I.card) (hn : 2 ≤ n) :
    Clouds l D X I A n := by
  have r (v : D.Place) : ∃ H ≥ 0, capacity (D.e v) A I < stationSize n →
      ∀ t, Readable (B.wire n) t (fun H => Y.window t v H (stationWord n))
        l (D.links v) (D.e v) A I H := by
    by_cases ha : capacity (D.e v) A I < stationSize n
    · obtain ⟨H,hH,R⟩ := Y.reads v A I n hI hn ha; exact ⟨H,hH, fun _ => R⟩
    · exact ⟨0, le_rfl, fun hh => False.elim (ha hh)⟩
  choose H hH R using r
  refine ⟨H, fun i => ?_⟩
  let W := fun v => Y.window i v (H v)
  have score (v : D.Place) : ∃ m : ProbabilityMeasure (Tape (D.e v) K),
      capacity (D.e v) A I < stationSize n →
      Spans l (D.links v) I m ∧ Score l A I (bill X i n (W v)) m := by
    by_cases ha : capacity (D.e v) A I < stationSize n
    · let L : Lens l (D.e v) A I :=
        { J := D.links v
          card := hI
          S := M.sys (stationWord n)
          d := stationSize n
          pos := stationSize_pos n
          room := ha
          W := B.wire n
          t := i
          cut := single X i n
          slots := single_slots h i n
          scalar := by
            intro f
            unfold single
            rw [← b.scalar]
            simp [inflate]
          part := fun ha => b.strip n ha
          V := fun H => Y.window i v H (stationWord n)
          scale := fun H hH => by rw [WordKit.Window.scale_eq, Y.scale _ _ _ hH]
          long := H v
          duration := hH v
          readable := R v ha i }
      obtain ⟨m,sm,qm⟩ := hc L
      exact ⟨m, fun _ => ⟨sm,qm _ le_rfl⟩⟩
    · exact ⟨⟨Measure.dirac (⊥,fun _ => 1),inferInstance⟩, fun hh => False.elim (ha hh)⟩
  choose m hm using score
  refine ⟨W,m,⟨?_,hm⟩, fun v => Y.scale _ _ _ (hH v)⟩
  intro s
  rw [b.raw]
  exact Y.pays i s (fun v => H v) (fun v => hH v)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
