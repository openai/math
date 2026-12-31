module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Drill
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Car.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Fledge
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp

/-!
Drill for a binary rig.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
open Cache.Freight

variable {c : Rider x U m Y}

namespace Rig
variable (r : Rig c)

abbrev brand := x.scenery.stamp m r.X
def coil : Battery c.M := fun i => c.t.aux i ⊗ₒ r.brand.aux i

end Rig

structure Crane (r : Rig c) where
  xPart : Battery c.M
  yPart : Battery c.M

namespace Crane
variable {r : Rig c} (d : Crane r)

def bank : Battery c.M := fun i => d.xPart i ⊗ₒ d.yPart i

def half (X : Face) (w : Qty) : Qty := fun k => if k.1 ∈ X.slots then w k else 0

def left (g : c.V) : c.V :=
  parting (m.station U r.X) d.xPart (half r.X g.width) g

def right (g : c.V) : c.V :=
  parting (m.station U Y) d.yPart (half Y g.width) g

def car (g : c.V) : Car r where
  box := r.brand.batch.mul (d.left g).box
  year := (d.left g).year
  v := d.right g

def flatten (s v : Batch c.M.N) (b : Bool) : Rib (joint b s v) (s.mul v) :=
  match b with
  | false => Rib.refl _
  | true => Rib.braid _ _

def hook (g : c.V) : Tape c.M (d.car g).keel (r.brand.batch.mul g.box) :=
  (flatten (c := c) _ _ r.side).band.seq
    ((Rib.assoc _ _ _).band.seq ((dart ((d.left g).box.mul (d.right g).box) g.box).wl _))

def drill [Serre.Available.{0}] : Drill c r.Z where
  stamp := r.coil
  bank := d.bank
  point g := (d.car g).deck
  head g := (d.car g).gate
  link g := (d.car g).foldTape (d.hook g) _

structure Funded (a b : ℝ) : Prop where
  x : Pace (m.station U r.X) d.xPart a
  y : Pace (m.station U Y) d.yPart b

structure Full (g : c.V) (w u : Qty) (a b : ℝ) : Prop where
  fit : (d.car g).Fit w u a b
  years : (d.car g).years =ᶠ[U.f] g.year + c.y.year
  seam : Seam U (d.hook g)

lemma Funded.pace {d : Crane r} {a b : ℝ} (f : d.Funded a b) :
    Pace (m.station U r.Z) d.bank (a * b) :=
  (f.x.mul f.y).congr fun _ => (Bench.rank_tensor ..).symm

lemma year_le {g h : c.V} (le : ∀ᶠ i in U.f, g.year i ≤ h.year i) :
    ∀ᶠ i in U.f, (d.car g).v.year i ≤ (d.car h).v.year i := by
  filter_upwards [le] with i k
  intro l
  change ((g.w i).onSlots Y.slots).width l ≤ ((h.w i).onSlots Y.slots).width l
  rw [Tokens.width_onSlots, Tokens.width_onSlots]
  split
  · exact k l
  · exact le_rfl

end Crane
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
