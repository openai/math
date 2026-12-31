module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Thread
public import OAI.NumberTheory.Langlands.FundamentalCurve.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows

/-!
# Threads of jets on wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

namespace Thread

variable {R S : Arith} {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
  {X : C} {A B U V : R.C} {A' B' : S.C}

def back (f : Thread F X A) (k : Mor B A) : Thread F X B :=
  open Classical in f.post (if h : k.IsIso then h.iso.inv else 0)

lemma back_eq (f : Thread F X A) {k : Mor B A} (h : k.IsIso) :
    f.back k = f.post h.iso.inv := by
  rw [back,dite_eq_left h]

lemma Rows.back {m : BasedTMap F G} {f : Thread F X A} {g : Thread G X A'}
    {i : Mor (m.c A) A'} {j : Mor (m.c B) B'} {k : Mor B A} {l : Mor B' A'}
    (p : Rows m f g i) (a : k.IsIso) (b : l.IsIso) (q : Patch j i (m.c.map k) l) :
    Rows m (f.back k) (g.back l) j := by
  rw [back_eq _ a,back_eq _ b]
  exact p.post (Patch.rev (i := m.c.iso a.iso) (j := b.iso) q.flip).flip

lemma Sends.back {f : Thread F X A} {g : Thread F X B}
    {i : Mor A B} {j : Mor U V} {k : Mor U A} {l : Mor V B}
    (p : Sends f g i) (a : k.IsIso) (b : l.IsIso) (q : Patch j i k l) :
    Sends (f.back k) (g.back l) j := by
  rw [back_eq _ a,back_eq _ b]
  exact p.post (Patch.rev (i := a.iso) (j := b.iso) q.flip).flip

lemma back_epic {f : Thread F X A} {k : Mor B A} (e : f.hom.Epic) (h : k.IsIso) :
    (f.back k).hom.Epic := by
  rw [back_eq _ h]
  exact e.seq h.iso.inv_epic

lemma Pause.back {c : Frost R} {f : Thread F X A} {g : Thread F X B}
    {k : Mor U A} {l : Mor V B}
    (p : Pause c f g) (a : k.IsIso) (b : l.IsIso) : Pause c (f.back k) (g.back l) := by
  rw [back_eq _ a,back_eq _ b]
  exact Pause.post p a.iso.inv_epic b.iso.inv_epic

end Thread

variable {R : Arith} [R.NeutralTensor] {W : WireClass R} (S T : HStage R W)
variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)
  {w : ℝ} (n : W.OK (t.T w))

def ambientThread (f : Profile G) :
    Thread W.incl n.inN (l.slots.slot w f).obj :=
  ⟨l.eval w f⟩

def spindle (f : Profile G) :
    Thread T.F n.inN ((T.slots l).slot w f).obj :=
  ⟨T.eval l w f n⟩

def gradeThread (f : Profile G) :
    Thread T.F n.inN ((T.slots l).grade w 0 f).obj :=
  (spindle T l n f).back ((T.slots l).inc w 0 f)

def spool (f : Profile G) (X : W.N) :
    Thread T.F (X ⊗ₒ n.inN) ((S.jet T l s w 0 f).c (S.F.bundle X).obj) :=
  ((gradeThread T l n f).pad X).back (S.jetBase T l s w 0 f X)

namespace Spool

variable {S T l s}
  (hw : 0 ≤ w) (amb : l.HasSlots) (h : S.JetLaws T l s) {f g : Profile G}
  (ok : (T.slots l).OK w f) (ok' : (T.slots l).OK w g)

include h ok

lemma gok : (T.slots l).GOK w 0 f :=
  h.slots.valid.gzero ok

lemma iso (X : W.N) : (S.jetBase T l s w 0 f X).IsIso :=
  (h.hasJet (gok h ok)).baseIso X

include amb in
lemma epi (hb : f.mass < w) (X : W.N) :
    (spool S T l s n f X).hom.Epic :=
  Thread.back_epic (Thread.pad_epic (Thread.back_epic (f := spindle T l n f)
    (h.slots.eval_epic amb ok hb n) (h.slots.valid.inc_zero_isIso ..)) X) (iso h ok X)

include hw

lemma compare :
    Thread.Rows T.realize.toBasedTMap (spindle T l n f) (ambientThread l n f)
      (h.slots.valid.compare_iso ok).iso.hom :=
  h.slots.valid.compare_eval n ok hw

include ok' in
lemma pause {c : Frost R}
    (p : Thread.Pause c (ambientThread l n f) (ambientThread l n g))
    (pad : ∀ {Z}, (c.pull T.realize.toMap).mem Z →
      ∀ D : T.H.Bundle, (c.pull T.realize.toMap).mem (D.obj ⊗ₒ Z)) (X : W.N) :
    Thread.Pause (c.pull T.realize.toMap) (spool S T l s n f X) (spool S T l s n g X) := by
  have q := p.pull (compare n hw h ok) (compare n hw h ok')
  have v := h.slots.valid
  have r := q.back (v.inc_zero_isIso w f) (v.inc_zero_isIso w g)
  exact (r.pad pad X).back (iso h ok X) (iso h ok' X)

include amb ok' in
lemma res (d : g ≤ f) (X : W.N) :
    Thread.Sends (spool S T l s n f X) (spool S T l s n g X)
      ((S.jetRes T l s w 0 f 0 g).app (S.F.bundle X).obj) := by
  have v := h.slots.valid
  have a := gok h ok
  have b := gok h ok'
  have p : Thread.Sends (spindle T l n f) (spindle T l n g) ((T.slots l).res w f g) :=
    h.slots.eval_res amb ⟨ok',ok,d⟩ hw n
  have q := p.back (v.inc_zero_isIso ..) (v.inc_zero_isIso ..) (v.gres_inc a b le_rfl d).symm
  exact (q.pad X).back (iso h ok X) (iso h ok' X) (h.res a b le_rfl d X).symm

variable {U : HStage R W} (u : S.JetLaws U l s) (og : (U.slots l).OK w g)
  {m : BasedTMap T.F U.F} (mv : T.Moves U l m f g)
include u og mv

lemma shuttle (X : W.N) :
    Thread.Rows m ((gradeThread T l n f).pad X) ((gradeThread U l n g).pad X)
      (Thread.wing m X (T.moveGrade U l m w 0 f 0 g)) := by
  have p : Thread.Rows m (spindle T l n f) (spindle U l n g) (T.moveSlot U l m w f g) :=
    mv.move.eval n ok og hw
  have z := u.slots.valid.zero_slot w
  refine Thread.Rows.pad (p.back (h.slots.valid.inc_zero_isIso ..)
    (u.slots.valid.inc_zero_isIso ..) ?_) X
  exact ((U.slots l).induce_inc _ (z.eq_to _)).symm

lemma post (d : S.JetPost T U l s m w 0 f 0 g) :
    ∃ α : AT ((S.jet T l s w 0 f).c.seq m.c) (S.jet U l s w 0 g).c,
      ∀ X, Thread.Rows m (spool S T l s n f X) (spool S U l s n g X)
        (α.app (S.F.bundle X).obj) := by
  obtain ⟨α,p⟩ := d
  exact ⟨α.hom,fun X => (shuttle n hw h ok u og mv X).back
    (iso h ok X) (iso u og X) (p X).symm⟩

lemma slide (X : W.N) :
    ∃ i, Thread.Rows m (spool S T l s n f X) (spool S U l s n g X) i := by
  exact ⟨_, (shuttle n hw h ok u og mv X).back (iso h ok X) (iso u og X)
    (stitch (m.c.iso (iso h ok X).iso).symm (iso u og X).iso.symm _).rev.flip⟩

end Spool
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
