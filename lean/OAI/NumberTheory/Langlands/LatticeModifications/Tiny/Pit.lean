module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Surtitles
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Recital

/-!
# Orchestra pit

Interface between low and high. The low side pays a pure-width
score and guarantees it can play seed and packet representatives.
The high side uses pair receipts.

The auxiliary front-of-house facts concern probe construction
and width positivity; split off to limit imports.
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

open _root_.CategoryTheory DG

variable {σ : Type} {d : Road x σ}

abbrev Opera.Test (o : Opera x y v U w) := v.test o.P.bids

abbrev Ticket.change (t : Ticket o) {a b : x.edict.Packet}
    (m : MX B a.val.box b.val.box) :
    MX _ (t.libretto a).val.box (t.libretto b).val.box :=
  (o.north.act m).wl t.overture.val.box

def FrontRow :=
  ∀ (σ : Type) [Fintype σ], ∀ d : σ → ℕ,
    (Probe.spec ℚ d).curtain.High (probeHigh d)

structure Ushers (o : Opera x y v U w) : Prop where
  support (s : w.Seed) : x.F.supports s.grain.width
  forward {s s' : w.Seed} {f : s ⟶ s'} :
    f ≠ 0 → s.grain.width ≤ s'.grain.width
  askable : Duo.Askable o.links o.sat
  boost (t : Ticket o) : ∃ F, o.links.left.Over t.overture F
  go (t : Ticket o) (a b : x.edict.Packet) (m) :
    x.edict.program.Go false a.val b.val m →
    (v.edict o.P.bids).program.Go false (t.libretto a).val (t.libretto b).val
      (t.change (a := a) (b := b) m)

abbrev Road.Good.post (h : d.Good) (p : Pad (d.opened w)) :=
  h.poster p.s p.x p.ok

structure Role (x : Pod S B) where
  q : x.edict.Packet
  flat : q.val.tag.yaw = 0
  one : x.test.rank q = 1

abbrev Role.atSeat (a : Role x) (s : w.Seed)
    (white : x.F.White (w.wx x s a.q).tag.width) : Poster x w :=
  ⟨s,a.q,a.flat,a.one,white⟩

abbrev Road.Good.role (h : d.Good) (p : d.Line) : Role x :=
  ⟨d.f.obj p,h.yaw p,h.rank p⟩

abbrev Role.seedMap (a : Role x) {s s' : w.Seed}
    (g : w.hedge.Arrow s.grain s'.grain) :=
  (g.shoot.mx.wl w.left.batch).wr a.q.val.box

abbrev Role.lineMap (a b : Role x) (s : w.Seed) (m : MX B a.q.val.box b.q.val.box) :=
  m.wl (w.left.batch.mul s.grain.box)

abbrev Ticket.seedMap (t : Ticket o) (a : Role x) {s s' : w.Seed}
    (g : w.hedge.Arrow s.grain s'.grain) :=
  (w.payload o.p o.z (s := s) (t := s') g).wr (t.libretto a.q).val.box

abbrev Ticket.lineMap (t : Ticket o) (a b : Role x) (s : w.Seed)
    (m : MX B a.q.val.box b.q.val.box) :=
  (t.change (a := a.q) (b := b.q) m).wl (w.context o.p o.z s).sheet.box

variable [Serre.Available.{0}] {H : Heart}

abbrev Band (o : Opera x y v U w) (H : Heart) :=
  Chord o.hearer.heart o.P.reader.heart H
    (fun (_ : Ticket o) p => o.hearer.obj (Poster.notice p))
    (fun t p => o.P.reader.obj (t.program p))
    Poster.Pure

abbrev Band.Pair (c : Band o H) (t : Ticket o) (p q : Poster x w)
    (m n) :=
  c.plays t (i := p) (j := q)
    ((c.left t).map (o.hearer.map p.notice q.notice m))
    ((c.right t).map (o.P.reader.map (t.program p) (t.program q) n))

structure Tuned (c : Band o H) : Prop where
  good : c.Good (crowd o) (fun t => t.mass⁻¹)
  zero (t : Ticket o) (p q) : c.plays t (i := p) (j := q) 0 0
  seed (t : Ticket o) (a : Role x) (s s' : w.Seed)
      (g : w.hedge.Arrow s.grain s'.grain) (u u') :
    c.Pair t (a.atSeat s u) (a.atSeat s' u')
      (a.seedMap (s := s) (s' := s') g)
      (t.seedMap a (s := s) (s' := s') g)
  line (t : Ticket o) (a b : Role x) (s : w.Seed) (m)
      (go : x.edict.program.Go false a.q.val b.q.val m) (u u') :
    c.Pair t (a.atSeat s u) (b.atSeat s u')
      (a.lineMap b s m) (t.lineMap a b s m)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
