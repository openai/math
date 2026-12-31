module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Record
public import OAI.NumberTheory.Langlands.Collision
public import OAI.NumberTheory.Langlands.Speaks
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Lift
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Slots record overlaps
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    {l : t.Label G} {A B : Profile G} {w : ℝ}

namespace ArithmeticIntersections.Tape.Label.HasSlots

variable (h : l.HasSlots)
  (ha : l.SlotOK w A) (hb : l.SlotOK w B)
  (hra : (t.T w).Rational (l.kernel w A))
  (hrb : (t.T w).Rational (l.kernel w B))

include h ha hb hra hrb

theorem record_clash (hw : 0 ≤ w) :
    l.Record w A B ((l.eval w A).clash (l.eval w B)) := by
  refine ⟨hra, hrb, ?_⟩
  rw [Mor.clash, h.valid.eval_ker ha hw, h.valid.eval_ker hb hw]
  exact ⟨.refl _⟩

theorem record_mark (hwa : A.mass < w) :
    l.Record w A B (l.mark w A B).quot := by
  have hw := A.mass_nonneg.trans hwa.le
  apply (h.record_clash ha hb hra hrb hw).of_iso
  rw [mark, ← h.valid.eval_ker hb hw]
  exact ((h.valid.eval_epic ha hwa).clash_q _).symm

theorem record_pair (hwa : A.mass < w) (hwb : B.mass < w) :
    l.Record w A B (bip.lift (l.eval w A) (l.eval w B)).range.quot := by
  apply (h.record_clash ha hb hra hrb (A.mass_nonneg.trans hwa.le)).of_iso
  exact ((h.valid.eval_epic ha hwa).clash_pair (h.valid.eval_epic hb hwb)).symm

end ArithmeticIntersections.Tape.Label.HasSlots

namespace FundamentalCurve.HStage.HasSlots

variable [R.NeutralTensor] {W : WireClass R} {S : HStage R W}
  (h : S.HasSlots l) (hl : l.HasSlots)
  (ha : (S.slots l).OK w A) (hb : (S.slots l).OK w B)
  (hra : (t.T w).Rational (l.kernel w A))
  (hrb : (t.T w).Rational (l.kernel w B))
  (n : W.OK (t.T w))

include h hl ha hb hra hrb

theorem record_clash (hw : 0 ≤ w) :
    l.Record w A B (S.realize.c ((S.eval l w A n).clash (S.eval l w B n))) :=
  (hl.record_clash (S.slotOK_ambient l ha) (S.slotOK_ambient l hb) hra hrb hw).of_iso
    ((h.covers_eval ha hw n).clash (h.covers_eval hb hw n) S.realize.exactC)

theorem record_push (hwa : A.mass < w) :
    l.Record w A B (S.realize.c ((S.eval l w A n).push (S.eval l w B n).ker).quot) := by
  apply (h.record_clash hl ha hb hra hrb n (A.mass_nonneg.trans hwa.le)).of_iso
  exact S.realize.c.iso ((h.eval_epic hl ha hwa n).clash_q _).symm

theorem record_pair (hwa : A.mass < w) (hwb : B.mass < w) :
    l.Record w A B (S.realize.c (bip.lift (S.eval l w A n) (S.eval l w B n)).range.quot) := by
  apply (h.record_clash hl ha hb hra hrb n (A.mass_nonneg.trans hwa.le)).of_iso
  exact S.realize.c.iso ((h.eval_epic hl ha hwa n).clash_pair (h.eval_epic hl hb hwb n)).symm

end FundamentalCurve.HStage.HasSlots

end OAI.NumberTheory.Langlands
