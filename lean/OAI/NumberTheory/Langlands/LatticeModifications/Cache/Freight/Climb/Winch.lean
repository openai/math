module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Climb.InclPlayed

/-! Board movement. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I M : Type}
  {x : Wharf K I M} {d : Bool}

namespace Climb
open Wharf Rig

variable {c : Climb x d} {D : Unit → ℕ} {s : Lab.Stencil Unit x.G}
variable (l : InclDial c.r.yrs x.U x.G x.m c.m D s) (h : c.Gust)

structure Lock {p} (e : c.n.valid p) (a w : x.Grain) : Prop where
  on : x.On a p
  north : c.y.On a (c.n.copy e)
  grow : x.Grow w

variable {p q : x.Parcel} {a b w v : x.Grain}
variable {e : c.n.valid p} {j : c.n.valid q}

variable [GeneralizedBooleanAlgebra M]

structure Fair (l : InclDial c.r.yrs x.U x.G x.m c.m D s) : Prop extends c.Ready where
  reg : x.b.Regular (score l |>.flute x.identity)
  reg' : c.y.b.Regular ((partner l).score.flute c.y.identity)

variable {l} (g : Fair l)
include g

theorem held (i : Lock e a w) : (play l h).Held d a e w where
  front := (play l h).X.nest d at_init g.reg i.on i.grow
  back := g.toReady.spire.nest d rfl rfl (partner l) g.reg' i.on.1 i.grow i.north (c.rises i.grow)

abbrev left (l : InclDial c.r.yrs x.U x.G x.m c.m D s) := (score l).flute x.identity
abbrev right (l : InclDial c.r.yrs x.U x.G x.m c.m D s) := (partner l).score.flute c.y.identity

abbrev ring (i : Lock e a w) : Pulse (play l h).gate
    (x.b.post (left l) d a p w)
    (c.y.b.post (right l) d a (c.n.copy e) w) :=
  (held h g i).pulse (g.toReady.playable l h)

theorem rings_wire (dir : d = false) (i : Lock e a w) (k : Lock e b w)
    (f : Shoot x.M a b) (s : x.Spins (bend f p))
    (t : c.y.Spins (bend (f.clone c.n.rev) (c.n.copy e))) :
    Carry (ring h g i).iso (ring h g k).iso
      ((left l).tube.stroke (lead f p w))
      ((right l).tube.stroke (lead (x := c.y) (f.clone c.n.rev) (c.n.copy e) w)) := by
  subst d
  have z := cousin c.cover (x.hold_seed i.on.1) (x.hold_seed k.on.1) f.tape
  exact Funicular.carry_belt (g.toReady.playable l h) (held h g i) (held h g k)
    (Buoy.roll (west l).lee s) (Buoy.roll (east l h).lee t)
    ((z.wl (play l h).hold.stamp).wr (x.hold_packet p))

theorem rings_arch (dir : d = false) (i : Lock e a w) (k : Lock j a w)
    (f : x.Tester p q) (f' : c.y.Tester (c.n.copy e) (c.n.copy j))
    (z : Cousin x.st (R := c.n.rev) f f')
    (s : x.Spins (arch a f)) (t : c.y.Spins (arch (x := c.y) a f')) :
    Carry (ring h g i).iso (ring h g k).iso
      ((left l).tube.stroke (Wharf.span a f w))
      ((right l).tube.stroke (Wharf.span (x := c.y) a f' w)) := by
  subst d
  exact Funicular.carry_belt (g.toReady.playable l h) (held h g i) (held h g k)
    (Buoy.roll (west l).lee s) (Buoy.roll (east l h).lee t)
    (z.wl ((play l h).hold.stamp.mul (x.hold_seed i.on.1)))

theorem rings_run (dir : d = true) (i : Lock e a w) (k : Lock e a v)
    (f : Shoot x.M w v) (s : x.Runs f)
    (t : c.y.Runs (f.clone c.n.rev)) :
    Carry (ring h g i).iso (ring h g k).iso
      ((left l).tube.stroke (haul (x.b.box a p) f))
      ((right l).tube.stroke (haul (M := c.y.M) (c.y.b.box a (c.n.copy e)) (f.clone c.n.rev))) := by
  subst d
  exact Funicular.carry_haul (g.toReady.playable l h) (held h g i) (held h g k)
    (Buoy.move (west l).lee s) (Buoy.move (east l h).lee t)
    (cousin c.cover (x.hold_grow i.grow) (x.hold_grow k.grow) f.tape)
