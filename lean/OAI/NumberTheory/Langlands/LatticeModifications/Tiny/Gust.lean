module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Pit
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Facing
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Courier
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-!
# Touring layouts

One layout has the payload shape. Another has the shape for plugging.
Use a ribbon, as in `Rees.Kiosk.Garnish`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

namespace Gust

open LoomNet

abbrev stock (v : Arena S B) := v.turret.parcel B

structure Edge (v : Arena S B) (p q : Poster x w) where
  seed : MX (v.turret.machine B) (stock v p.s.grain.box) (stock v q.s.grain.box)
  lib : MX (v.turret.machine B) (stock v p.q.val.box) (stock v q.q.val.box)

abbrev Loom (v : Arena S B) (x : Pod S B) (w : Kiosk B) :=
  LoomNet (v.turret.machine B) (Edge (x := x) (w := w) v)

section
variable (v x w)

abbrev seed : Loom v x w :=
  ⟨fun p => stock v p.s.grain.box, Edge.seed⟩

abbrev lib : Loom v x w :=
  ⟨fun p => stock v p.q.val.box, Edge.lib⟩

end

variable (t : Ticket o)

abbrev notice (v : Arena S B) (x : Pod S B) (w : Kiosk B) : Loom v x w :=
  ((still (stock v w.left.batch)).joint (seed x v w)).joint (lib x v w)

abbrev source : Loom v x w :=
  (notice v x w).joint (still (stock v t.extra))

abbrev target : Loom v x w :=
  ((still (stock v o.z.batch)).joint ((seed x v w).joint (still (stock v w.satellite.box)))).joint
    ((still t.overture.val.box).joint (lib x v w))

def unfoldExtra : Ribbon (still (stock v t.extra) : Loom v x w)
    (((still (stock v w.right.batch)).joint (still (stock v w.satellite.box))).joint
      (still t.overture.val.box)) where
  side _ := .of fun _ =>
    { reindex := ⟨fun _ => (((),()),()),fun _ => (),fun _ => rfl,fun _ => rfl⟩
      degree := fun _ => rfl
      iso := fun _ => .ofEq rfl }
  comm _ := by
    dsimp only [still,joint]
    rw [MX.wr_id,MX.wl_id,MX.seq_id,MX.wr_id,MX.wl_id,MX.seq_id,MX.seq_id,MX.id_seq]

def ribbon : Ribbon (source t) (target t) :=
  ((unfoldExtra t).tail _).trans <|
    (reflow (stock v w.left.batch) (stock v w.right.batch) (stock v o.z.batch) _ (fun _ =>
      { reindex := ⟨fun _ => (),fun _ => ((),()),fun _ => rfl,fun _ => rfl⟩
        degree := fun _ => (o.sibling.split _).symm
        iso := fun _ => .ofEq (o.sibling.aux _).symm }) _ _ _).trans <|
        ((twist _ _).tail _)

end Gust

namespace Ticket

variable (t : Ticket o) (p q : Poster x w)

/-- Stocking the playbill with a company move. -/
abbrev pack (m : MX B p.notice.box q.notice.box) :
    MX _ (t.playbill p).box (t.playbill q).box :=
  (o.north.act m).wr (v.turret.parcel B t.extra)

lemma programLit : Lit (v.edict o.P.bids).st v.head (t.program p) :=
  o.ready.lit o.sibling (t.pair p)

abbrev face : Facing (v.edict o.P.bids).st v.head (t.playbill p) (t.program p) :=
  ⟨(Gust.ribbon t).side _,rfl,t.programLit p⟩

variable [Serre.Available.{0}]

lemma resonance (o : Opera x y v U w) :
    Resonant (v.edict o.P.bids).st v.head (passage o.P) o.P.reader where
  toReads := o.credit.reads
  across {p q f} a b e := by
    refine o.credit.passage.growth _ _ _ a b ?_ ?_ (Guard.ok_any _)
    · rw [e]; exact Filter.Eventually.of_forall fun _ => le_rfl
    · rw [e, PIT.Heading.relax, sub_self]
      exact o.credit.basic.heading.zero

abbrev dress := (t.face p).iso (resonance o)

def Licensed (m : MX B p.notice.box q.notice.box)
    (f : Mor (o.P.reader.obj (t.program p)) (o.P.reader.obj (t.program q))) :=
  (passage o.P).pass false (t.playbill p) (t.playbill q) (t.pack p q m) ∧
  o.P.reader.map (t.playbill p) (t.playbill q) (t.pack p q m) ≫ₐ (t.dress q).hom =
    (t.dress p).hom ≫ₐ f

lemma license (m : MX B p.notice.box q.notice.box)
    (n : MX (v.turret.machine B) (t.program p).box (t.program q).box)
    (h : (passage o.P).pass false (t.program p) (t.program q) n)
    (e : Gust.Edge v p q)
    (left : (Gust.source t).run e = t.pack p q m)
    (right : (Gust.target t).run e = n) :
    t.Licensed p q m (o.P.reader.map _ _ n) := by
  refine (t.face p).toward (t.face q) (resonance o) h ?_
  rw [← left, ← right]
  exact (Gust.ribbon t).comm e

open Gust LoomNet

theorem seed_license (a : Role x) (s s' : w.Seed)
    (g : w.hedge.Arrow s.grain s'.grain) (u u') :
    t.Licensed (a.atSeat s u) (a.atSeat s' u')
      (a.seedMap (s := s) (s' := s') g)
      (o.P.reader.map _ _ (t.seedMap a (s := s) (s' := s') g)) := by
  have k := Kiosk.forward_of_arrow (s := s) (t := s') g
  refine t.license _ _ _ _ ?_ ⟨o.north.act g.shoot.mx, MX.id _ _⟩ ?_ ?_
  · exact o.ready.payload_pass o.sibling o.credit
      (t.pair (a.atSeat s u)) (t.pair (a.atSeat s' u')) k _
  · dsimp only [source,notice,joint,still,lib]
    simp only [MX.wr_id,MX.wl_id,MX.id_seq,MX.seq_id]; rfl
  · dsimp only [target,joint,still,lib]
    simp only [MX.wr_id,MX.wl_id,MX.id_seq,MX.seq_id]; rfl

theorem line_license (e : Ushers o)
    (a b : Role x) (s : w.Seed) (m)
    (go : x.edict.program.Go false a.q.val b.q.val m) (u u') :
    t.Licensed (a.atSeat s u) (b.atSeat s u')
      (a.lineMap b s m)
      (o.P.reader.map _ _ (t.lineMap a b s m)) := by
  refine t.license _ _ _ _ ?_ ⟨MX.id _ _,o.north.act m⟩ ?_ ?_
  · exact o.ready.parcel_pass o.sibling o.credit
      (t.pair (a.atSeat s u)) (t.pair (b.atSeat s u')) (e.go t _ _ _ go)
  · dsimp only [source,notice,joint,still,seed]
    simp only [MX.wr_id,MX.wl_id,MX.id_seq,MX.seq_id]; rfl
  · dsimp only [target,joint,still,seed]
    simp only [MX.wr_id,MX.wl_id,MX.id_seq,MX.seq_id]; rfl

theorem id_license : t.Licensed p p (MX.id _ _) (aid _) := by
  have e : t.pack p p (MX.id _ _) = MX.id _ _ := MX.wr_id ..
  unfold Licensed
  rw [e]
  have h := o.credit.reads.id _ (t.face p).source
  exact ⟨h.1,by rw [h.2]; simp⟩

variable {t p q}

theorem Licensed.seq {s : Poster x w} {m n f g}
    (h : t.Licensed p q m f) (k : t.Licensed q s n g) :
    t.Licensed p s (m.seq n) (f ≫ₐ g) := by
  have e : t.pack p s (m.seq n) = (t.pack p q m).seq (t.pack q s n) :=
    MX.wr_seq (o.north.act m) (o.north.act n) _
  have law := o.credit.reads.seq (t.face p).source (t.face q).source (t.face s).source h.1 k.1
  unfold Licensed
  rw [e]
  refine ⟨law.1,?_⟩
  rw [law.2,Mor.seq_assoc,k.2,← Mor.seq_assoc,h.2,Mor.seq_assoc]

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
