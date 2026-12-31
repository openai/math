module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Cleaves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Pure phase cells on boxes and windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

section
variable {G : Type} {s : Set G}

abbrev panel (s : Set G) : Set (TimeGroup G) := Prod.snd ⁻¹' s

lemma pane [MeasurableSpace G] (hs : MeasurableSet s) :
    MeasurableSet (panel s) := measurable_snd hs

open Set

lemma stripe [MeasurableSpace G] [TopologicalSpace G] [CompactSpace G]
    {L : ℝ} (B : Box L) (hs : MeasurableSet s) :
    B.profile.restrict (pane hs) = B.bar hs := by
  ext z
  rw [Profile.coe_restrict]
  by_cases hz : z ∈ panel s
  · rw [indicator_of_mem hz, Box.profile]
    by_cases hw : z.1.toAdd ∈ B.band.region
    · rw [B.bar_mem .univ ⟨hw,trivial⟩, B.bar_mem hs ⟨hw,hz⟩]
    rw [B.bar_notMem _ fun p => hw p.1, B.bar_notMem _ fun p => hw p.1]
  rw [indicator_of_notMem hz, B.bar_notMem hs fun p => hz p.2]
end


namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

variable (r B)

abbrev cell (w) (s : Set G) := r.mask B w (panel s)
abbrev column (w p a b s) := P.sp p a b (r.S B w) (r.cell B w s)

abbrev Seated (w p a b) (N : Sb (r.win B w p a b)) : Prop :=
  ∀ ⦃s⦄, MeasurableSet s → Meter.Binary (r.column B w p a b s) (r.column B w p a b sᶜ) N

variable {r B}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G] {p : Nat.Primes} {w a b : ℝ}
variable {s t : Set G}

lemma cell_gen (hs : MeasurableSet s) :
    r.cell B w s = (r.mixer B w).gen.join fun i => (r.label i).cell B (w + r.offset i) s := by
  rw [cell, r.mask_eq _ _ (pane hs)]
  change (r.mixer B w).gen.join
    (fun i => (r.label i).slotK B _ (B.profile.restrict (pane hs.compl))) = _
  rw [stripe _ hs.compl]
  congr 1
  funext i
  rw [(h.phase i).label.slot_bar_self (h.phase i).tape _ _ hs.compl, compl_compl]

variable (hp : p ∈ r.motion.retained)
include hp

lemma column_eq (hs : MeasurableSet s) :
    r.column B w p a b s =
    (r.red B w p a b).join fun i => (r.label i).spCell p B (w + r.offset i) a b s := by
  have := h.valid.places.spec hp
  rw [column, h.cell_gen hs]
  exact (r.mixer B w).sp (P.spec p) _ _ _

variable (ab : a ≤ b)
include ab

lemma disjoint (hs : MeasurableSet s) :
    Disjoint (r.column B w p a b s) (r.column B w p a b sᶜ) := by
  rw [h.column_eq hp hs, h.column_eq hp hs.compl, disjoint_iff, ← Mix.inf]
  conv_rhs => rw [← (r.red B w p a b).bot]
  exact congrArg _ (funext fun i => ((h.phase i).localAt hp).disjoint _ _ ab hs)

variable {U : (r.S B w).Cut}

lemma spec_seat (u : r.Splits B w U) :
    r.Seated B w p a b (P.sp p a b (r.S B w) U) := by
  intro s hs
  have := h.valid.places.spec hp
  exact (Cleaves.rank (u _ (pane hs)) ((P.spec p).spMono a b _)
    (h.disjoint hp ab hs)).split

lemma column_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    r.column B w p a b (s ∩ t) = r.column B w p a b s ⊓ r.column B w p a b t := by
  have := h.valid.places.spec hp
  change P.sp p a b (r.S B w) (r.mask B w (panel s ∩ panel t)) = _
  rw [h.inter _ _ (pane hs) (pane ht)]
  exact (Cleaves.rank (h.mask_splits _ _ (pane hs) _ (pane ht)) ((P.spec p).spMono a b _)
    (h.disjoint hp ab ht)).left.symm

omit ab in
lemma column_top : r.column B w p a b Set.univ = ⊤ := by
  have := h.valid.places.spec hp
  change P.sp p a b (r.S B w) (r.mask B w Set.univ) = _
  rw [h.univ]
  exact (P.spec p).sp_top ..


end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
