module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RangeBeat
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Lift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RangeBeat.RangeBeatMake
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! Beats for radices on horizontal slots -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {W : WireClass R}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G} {S : HStage R W}

theorem HasSlots.beat_aux
    (h : S.HasSlots l) (l' : l.HasSlots) (ht : t.Valid) {p} (hp : p ∈ t.uses)
    {f u w} (hf : (S.slots l).OK u f) (uw : u ≤ w)
    (B : Box L) (hB : f ≤ B.profile)
    {d} (hd : 0 ≤ d) (up : (P.place p).CapturesLoss (t.radS p B u w) d) :
    RangeBeat S.realize.toMap (P.place p) (B.lowerDepth p (w - u)) d
      ((S.slots l).slot u f) ((S.slots l).slot w f) ((S.slots l).rad p u w f) := by
  have hg := h.valid.mono hf uw
  have hf' := S.slotOK_ambient l hf
  have hg' := S.slotOK_ambient l hg
  let i := (h.valid.compare_iso hf).iso
  let j := (h.valid.compare_iso hg).iso
  refine RangeBeat.of_cover ((h.valid.rank hf).trans (h.valid.rank hg).symm)
    (ht.sharp B hp uw).generic (ht.lower B hp uw) up hd
    ((l'.valid.boxMap_epic B hf' hB).seq i.inv_epic)
    ((l'.valid.boxMap_epic B hg' hB).seq j.inv_epic) ?_
  have eq : S.realize.toMap.c.map ((S.slots l).rad p u w f) ≫ₐ j.hom =
      i.hom ≫ₐ l.slots.rad p u w f :=
    h.valid.compare_rad hp hf uw
  apply j.hom_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc (l.boxMap B w f), j.inv_hom, Mor.seq_aid,
      ← l'.valid.boxMap_rad B hp hf' hB uw,
      Mor.seq_assoc (_ ≫ₐ i.inv), eq, Mor.seq_assoc _ i.inv,
      ← Mor.seq_assoc i.inv, i.inv_hom, Mor.aid_seq]
