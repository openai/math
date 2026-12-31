module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Round.Signal.Transmission
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.DyeLoom

/-!
# Posting through a saturated loom
-/


set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Mirror
open scoped Ac

variable {L : Ac.{0}} [Tensor L] {I : Type} {U : UFrame I}
  {A : I → Gear} {z : ∀ i, TFun L (A i).N}
  {B : Bench} {s : Socket B} {D : Depot s.palet} {θ : TFun L B.N}
  {K : Ac.{0}} [Tensor K] {F : TFun K B.N} {J : ∀ i, TFun K (A i).N}

namespace Bridge
variable (r : Round D θ U A z) (b : Bridge D θ z F J)

def Signed {X Y : B.N} (D : Depot s.palet) (e : IsoA X Y) : Prop :=
  D.ink.allows e.hom ∧ D.ink.allows e.inv

lemma join {X Y Z} {e : IsoA X Y} {f : IsoA Y Z} (h : Signed D e) (k : Signed D f) :
    Signed D (e.trans f) := ⟨D.ink.seq h.1 k.1,D.ink.seq k.2 h.2⟩

include r b in
lemma script : D.Script F := by
  have k : D.Script (b.wire.seq θ) := {
    arrow _ := r.script.arrow _
    mul X Y := join (r.script.mul _ _) (f:=θ.iso (b.wire.mul X Y))
      ⟨r.script.arrow _,r.script.arrow _⟩
    unit := join r.script.unit (f:=θ.iso b.wire.unit) ⟨r.script.arrow _,r.script.arrow _⟩ }
  constructor
  · intro X Y a
    have v := D.ink.seq (b.ink X).2 (D.ink.seq (k.arrow a) (b.ink Y).1)
    rwa [b.src.natural, IsoA.inv_hom_seq] at v
  · intro X Y
    let w := (b.src.app X).tensor (b.src.app Y)
    have e : F.mul X Y =
        w.symm.trans (((b.wire.seq θ).mul X Y).trans (b.src.app _)) := by
      apply IsoA.ext
      dsimp only [IsoA.trans,IsoA.symm]
      rw [b.src.mul]
      exact (w.inv_hom_seq _).symm
    rw [e]
    refine join ⟨?_,?_⟩ (join (k.mul ..) (b.ink _))
    · exact D.closed.map (b.ink _).2 (b.ink _).2
    · exact D.closed.map (b.ink _).1 (b.ink _).1
  · have e : F.unit = (b.wire.seq θ).unit.trans (b.src.app _) := IsoA.ext b.src.unit.symm
    rw [e]
    exact join k.unit (b.ink _)

def left :
    TI (b.wire.seq r.script.write) (b.script r).write where
  app X := D.ink.iso _ (b.ink X)
  natural a := D.ink.faithful (b.src.natural a)
  mul X Y := D.ink.faithful (b.src.mul X Y)
  unit := D.ink.faithful b.src.unit

include b in
lemma bounded (m : Broadcast.Bounded U A z) :
    Broadcast.Bounded U A J := by
  intro X
  obtain ⟨k,p⟩ := m (b.wire X)
  refine ⟨k,p.mono fun i h => Eq.trans_le ?_ h⟩
  exact ((A i).c.isRank.iso ((b.tgt i).app X)).symm

def right (m : Broadcast.Bounded U A z) (l : Loom U A) :
    TI (b.wire.seq (m.run l)) ((b.bounded m).run l) where
  app X := l.P.liftIso (Ac.piIso fun i => (b.tgt i).app X)
  natural f := l.P.incl_faithful (Mor.pi_ext fun i => (b.tgt i).natural f)
  mul X Y := l.P.incl_faithful (Mor.pi_ext fun i => (b.tgt i).mul X Y)
  unit := l.P.incl_faithful (Mor.pi_ext fun i => (b.tgt i).unit)

open TFun.TIso

variable (m : Broadcast.Bounded U A z) (l : Loom U A)
    (d : Dye D.shop l.H.c) (q : TI (r.script.write.seq d.f) (m.dest l))

def press : Press D F U A J where
  script := b.script r
  p := {
    loom := l
    d := d
    bounded := (b.bounded m).mem l
    battery := fun X => by
      have w : Function.Bijective r.script.write.obj := r.bij
      obtain ⟨Y,rfl⟩ := w.2 X
      exact ⟨_,⟨q.app Y⟩⟩
    agree := ((((b.left r).symm.post d.f).trans (assoc ..)).trans
      (q.pre b.wire)).trans ((TI.symm (assoc ..)).trans ((b.right m l).post l.e)) }

lemma view (X) (a : s.palet.Cut (F X)) (x) (h : D.sal a) :
    (b.press r m l d q).View X a x ↔
      (m.wave l).cls (X:=b.wire X)
        (fun i => (A i).c.map ((b.tgt i).app X).inv (x i)) =
      l.H.c.map (q.app (b.wire X)).hom
        (d.sp (D.g.map ((b.left r).app X).inv a)) := by
  let Y := b.wire X
  let Z := ((b.script r).write X)
  let L := (b.left r).app X
  let R := (b.right m l).app X
  have hom : ((b.press r m l d q).p.agree.app X).hom =
      d.f.map L.inv ≫ₐ (q.app Y).hom ≫ₐ l.e.map R.hom := by
    change ((d.f.map L.inv ≫ₐ aid _) ≫ₐ (q.app Y).hom) ≫ₐ
      (aid _ ≫ₐ l.e.map R.hom) = _
    rw [Mor.seq_aid,Mor.aid_seq,Mor.seq_assoc]
  let w := l.knit ((b.bounded m).run l X) x
  have rhs : l.H.c.map (l.e.map R.inv) w =
      (m.wave l).cls (X:=Y) (fun i => (A i).c.map ((b.tgt i).app X).inv (x i)) :=
    l.map R.inv x
  change w = l.H.c.map _ (d.sp (X:=Z) a) ↔ _
  erw [hom,l.H.c.map_seq,l.H.c.map_seq,d.map_iso h L.inv_isIso, ← rhs]
  constructor
  · intro e
    rw [e]
    exact l.H.c.map_hom_inv (l.e.iso R) _
  · intro e
    erw [← e]
    exact (l.H.c.map_inv_hom (l.e.iso R) _).symm

end Bridge

lemma Round.send (r : Round D θ U A z) (b : Bridge D θ z F J) (s : Saturated U A) :
    r.Law b := by
  obtain ⟨l,p,f⟩ := s
  have m := r.cast.bounded
  obtain ⟨link,e⟩ := (m.wave l).compare r.cast (m.onto l)
  let c : r.Signal l.H.c (m.dest l) := {
    full := p
    faithful := f
    link := link
    hits := by
      intro X a h
      obtain ⟨y,k⟩ := r.sal a h
      exact ⟨_,(e y).trans k.symm⟩ }
  obtain ⟨d,q,u⟩ := c.dye
  refine ⟨b.press r m l d q, ?_⟩
  intro X a x h
  rw [b.view _ _ _ _ _ _ _ _ h]
  have h' := (u _ (D.map (b.src.app X).inv h)).2
  rw [← h', ← e]
  exact (eq_comm.trans ((show Function.Injective c.link.sb from c.link.injective).eq_iff.symm))

public theorem roundKit : RoundKit := ⟨Round.send⟩

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
