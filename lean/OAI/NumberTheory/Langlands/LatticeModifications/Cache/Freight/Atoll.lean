module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Cove

/-! Two-slot fare authority generic enough for both S and T. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}



structure Atoll (x : Years K S) (U : UFrame I) (m : S.Records)
    (F G : Face) (A B : x.Layouts) (r : Recipe U (x.lamp m) Z)
    (lx ly : Qty → Prop) where
  left : Coast (x.resize A) U F m
  right : Coast (x.resize B) U G m
  face : Face
  fork : (m.station U F).Fork (m.station U G) (m.station U face)
  muzzleL : Muzzle (m.station U F) ((m.station U face).onSlots F.slots)
  muzzleR : Muzzle (m.station U G) ((m.station U face).onSlots G.slots)
  basin : Basin (m.station U face) (x.lamp m) F.slots G.slots
  sync : ∃ z, fork.Sync (permanent x U F m).mark (permanent x U G m).mark z
  wide : Qty → Prop
  add {q q'} : lx q → ly q' → wide (q+q')
  wl {q} : lx q → F.White q
  wr {q} : ly q → G.White q

namespace Atoll
variable {r : Recipe U (x.lamp m) Z} {lx ly}
variable (b : Atoll x U m F G A B r lx ly)

def Offers := Bridges (m.station U b.face) (x.lamp m) F.slots G.slots r b.wide

abbrev symm : Atoll x U m G F B A r ly lx :=
  ⟨b.right,b.left,b.face,b.fork.symm,b.muzzleR,b.muzzleL,b.basin.symm,
   ⟨_,b.sync.choose_spec.symm⟩,b.wide,fun a d => by rw [add_comm]; exact b.add d a,
   b.wr,b.wl⟩

theorem Offers.symm {b : Atoll x U m F G A B r lx ly} (o : b.Offers) :
    b.symm.Offers := Bridges.symm o

structure Stamped (s t : Stamp (x.machine m)) : Prop where
  left : s.Scaled (m.station U F) 1
  right : t.Scaled (m.station U G) 1
  sync : ∃ z, b.fork.Sync s.mark t.mark z

theorem stamped : b.Stamped (permanent x U F m) (permanent x U G m) :=
  ⟨b.left.scale,b.right.scale,b.sync⟩

variable {a : Flute (x.resize B) U G m l H}

abbrev cove (e : a.via.Exact) : a.tube.Cove r :=
  ⟨m.station U b.face, m.station U F, m.station U G, b.fork, F.slots, G.slots,
    b.muzzleL, b.muzzleR, b.left.pad, b.right.pad, b.basin,b.wide,e⟩

end Atoll

abbrev pile (s : Stamp (x.machine m)) (v : Grain (x.machine m).N)
    (p : Packet x U F m) := stack s.batch v.box p.val.box

abbrev cost (v : Grain (x.machine m).N) (p : Packet x U F m) :=
  v.width + p.val.tag.width

abbrev Flute.cost (a : Flute x U F m l H) (v : Grain (x.machine m).N) :=
  fun t => Freight.cost v (a.tick t)

