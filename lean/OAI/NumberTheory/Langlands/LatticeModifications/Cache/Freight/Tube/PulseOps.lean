module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.TubeOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Escrow

/-! Moving pulses via the joint square. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable {a : Tube l H M} {b : Tube l H N}
variable {p p' : a.Pier Z} {q q' : b.Pier Z} {g : Gate a b}

abbrev Pier.Firm (p : a.Pier Z) := IsIso (a.send p.enter)

def Pier.lock (p : a.Pier Z) (hp : p.Firm) : a.rate p.v ≅ a.obj p.goal :=
  have := hp
  asIso (a.send p.enter)

namespace Pulse
variable (s : Pulse g p q) (t : Pulse g p' q')

theorem carries : Carry s.iso s.joint (a.send p.enter) (b.send q.enter) := s.entry

theorem locked (hp : p.Firm) (hq : q.Firm) :
    p.lock hp ≪≫ s.joint ≪≫ (q.lock hq).symm = s.iso :=
  Carry.determine s.carries

theorem earn : Earn p.cut q.cut s.joint := s.earns

include s in
theorem seed : a.seed p.v ∧ b.seed q.v := s.can.seeds

variable {f : Shoot M p.v p'.v} {u : Shoot N q.v q.v} {v : Shoot N q.v q'.v}

theorem move_iff :
    s.Move t f u v ↔ Draw s.iso t.iso (a.stroke f) (b.stroke u) (b.stroke v) := Iff.rfl

theorem move_id :
    s.Move t f (.id N q.v) v ↔ Carry s.iso t.iso (a.stroke f) (b.stroke v) := by
  rw [move_iff, stroke_id, Draw.id_peg]

end Pulse

/-- Pier squares on edges. -/
def Pier.Edge (p p' : a.Pier Z) (f : Shoot M p.v p'.v)
    (h : a.obj p.goal ⟶ a.obj p'.goal) : Prop :=
  a.stroke f ≫ a.send p'.enter = a.send p.enter ≫ h

theorem Pier.Edge.lock {f : Shoot M p.v p'.v} {h}
    (e : p.Edge p' f h) (hp : p.Firm) (hp' : p'.Firm) :
    Carry (p.lock hp) (p'.lock hp') (a.stroke f) h := e

namespace Pulse
variable (s : Pulse g p q) (t : Pulse g p' q')
variable (hp : p.Firm) (hp' : p'.Firm) (hq : q.Firm) (hq' : q'.Firm)
include hp hp' hq hq'

theorem move {f u v x y z}
    (ef : p.Edge p' f x) (eu : q.Edge q u y) (ev : q.Edge q' v z)
    (h : Draw s.joint t.joint x y z) : s.Move t f u v := by
  rw [move_iff, ← s.locked hp hq, ← t.locked hp' hq']
  exact (h.post (eu.lock hq hq).symm (ev.lock hq hq').symm).pre (ef.lock hp hp')

theorem carry {f v x z}
    (ef : p.Edge p' f x) (ev : q.Edge q' v z)
    (h : Carry s.joint t.joint x z) : Carry s.iso t.iso (a.stroke f) (b.stroke v) := by
  rw [← s.locked hp hq, ← t.locked hp' hq']
  exact (ef.lock hp hp').trans (h.trans (ev.lock hq hq').symm)

