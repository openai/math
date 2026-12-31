module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Lift

/-!
# Transport of slots

The move comparison `moveSlot` is used both for translation (right
translation of profile at same level) and compatibilities over level
changes. Its specification is `Moves`.

We compare slots for two profiles on one labeled tape, at *common*
widths in scope in the respective stages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G)
variable (m : BasedTMap S.F T.F)

/-- A `Move` intertwines evaluation and radices. -/
structure Move (f g : Profile G)
    (i : ∀ w, Mor (m.c ((S.slots l).slot w f).obj) ((T.slots l).slot w g).obj) :
    Prop where
  iso {w} : (S.slots l).OK w f → (T.slots l).OK w g → (i w).IsIso
  eval {w} (n) : (S.slots l).OK w f → (T.slots l).OK w g → 0 ≤ w →
    m.c.map (S.eval l w f n) ≫ₐ i w = (m.ciso n.inN).hom ≫ₐ T.eval l w g n
  rad {w p v} : (S.slots l).OK w f → (T.slots l).OK w g → p ∈ t.uses → w ≤ v →
    m.c.map ((S.slots l).rad p w v f) ≫ₐ i v = i w ≫ₐ (T.slots l).rad p w v g

/-- Existence of the comparison. -/
def Moves (f g : Profile G) : Prop := ∃ i, S.Move T l m f g i

/-- The comparison. -/
def moveSlot (w : ℝ) (f g : Profile G) :
    Mor (m.c ((S.slots l).slot w f).obj) ((T.slots l).slot w g).obj :=
  open Classical in if h : S.Moves T l m f g then h.choose w else 0

variable {S T l m} in
theorem Moves.move {f g} (h : S.Moves T l m f g) :
    S.Move T l m f g (S.moveSlot T l m · f g) := by
  unfold moveSlot
  simp only [dite_eq_left h]
  exact h.choose_spec

/-- The induced comparison of grades. -/
def moveGrade (w : ℝ) (a b a' b' : Profile G) :
    Mor (m.c ((S.slots l).grade w a b).obj) ((T.slots l).grade w a' b').obj :=
  (T.slots l).induce w a' b'
    (m.c.map ((S.slots l).inc w a b) ≫ₐ S.moveSlot T l m w b b')

/-- Sufficient criterion for transport: preservation of evaluation kernels
as subobjects at common broad widths. -/
def KernelMove (f g : Profile G) : Prop :=
  ∀ w, (S.slots l).OK w f → (T.slots l).OK w g →
    f.mass < w → g.mass < w → ∀ n,
      m.sub (S.eval l w f n).ker = (T.eval l w g n).ker

/-- Compatibility on realized wire cuts (source-level compatibility for jets).
Used when changing levels and for compatibility with form completion. -/
def Over (m : BasedTMap S.F T.F) : Prop :=
  ∀ ⦃X : W.N⦄ (p : (S.F.bundle X).Cut), T.realize.cut (m.cut p) = S.realize.cut p

end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
