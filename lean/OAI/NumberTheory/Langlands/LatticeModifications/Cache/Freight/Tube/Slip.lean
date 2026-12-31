module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.PulseOps

/-! Local slip, composed on either side of pulses. -/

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

structure Slip (p q : a.Pier Z) where
  iso : a.rate p.v ≅ a.rate q.v
  raft : a.Raft iso
  joint : a.obj p.goal ≅ a.obj q.goal
  entry : Carry iso joint (a.send p.enter) (a.send q.enter)
  earn : Earn p.cut q.cut joint

variable {p q p' q' : a.Pier Z} {r s r' s' : b.Pier Z}

abbrev Slip.symm (u : Slip p q) : Slip q p :=
  ⟨_, u.raft.symm, _, u.entry.symm, u.earn.symm⟩

abbrev Slip.solo {g : Gate a a} (u : Slip p q)
    (k : a.seed p.v → g.allows (Iso.refl (a.rate p.v))) :
    Pulse g p q :=
  ⟨_, _, u.entry, Gate.canSelf u.raft (k u.raft.seeds.1), u.earn⟩

variable {g : Gate a b}

abbrev Pulse.adjust (c : Pulse g q s) (l : Slip p q) (r' : Slip r s) :
    Pulse g p r :=
  ⟨_, _, l.entry.trans (c.carries.trans r'.entry.symm),
    c.can.move l.raft.symm r'.raft.symm _ (by simp [Carry]),
    l.earn.trans (c.earn.trans r'.earn.symm)⟩

variable {c : Pulse g q s} {c' : Pulse g q' s'}
    {k : Slip p q} {k' : Slip p' q'}
    {u : Slip r s} {u' : Slip r' s'}

def Slip.Rides (l : Slip p q) (l' : Slip p' q') (f : Shoot M p.v p'.v) (f' : Shoot M q.v q'.v) :=
  Carry l.iso l'.iso (a.stroke f) (a.stroke f')

theorem Pulse.Move.adjust {f d n f' d' n'} (m : c.Move c' f' d' n')
    (x : k.Rides k' f f') (y : u.Rides u d d') (z : u.Rides u' n n') :
    (c.adjust k u).Move (c'.adjust k' u') f d n :=
  Draw.pre (Draw.post m (Carry.symm y) (Carry.symm z)) x

theorem Slip.rides (hp : p.Firm) (hp' : p'.Firm) (hq : q.Firm) (hq' : q'.Firm)
    {f f' x x'} (i : p.Edge p' f x) (j : q.Edge q' f' x')
    (h : Carry k.joint k'.joint x x') :
    k.Rides k' f f' := by
  have e : p.lock hp ≪≫ k.joint ≪≫ (q.lock hq).symm = k.iso := k.entry.determine
  have e' : p'.lock hp' ≪≫ k'.joint ≪≫ (q'.lock hq').symm = k'.iso := k'.entry.determine
  rw [Slip.Rides, ← e, ← e']
  exact (i.lock ..).trans (h.trans (j.lock ..).symm)

