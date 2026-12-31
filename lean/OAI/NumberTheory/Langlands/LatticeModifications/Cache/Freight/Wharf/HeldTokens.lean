module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Buoy.Nest.WharfNest

/-! Every grown seed, stamp, packet lives on its year's token ground. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


namespace Wharf
variable (x : Wharf K I Z)

abbrev st := x.m.station x.U x.b.face

theorem hold_seed {a} (h : x.Seed a) : x.st.Holds a.box :=
  (x.b.left.setup.parcel (⟨_,h⟩,0)).toClear.holds

theorem hold_grow {w} (h : x.Grow w) : x.st.Holds w.box :=
  (x.b.right.setup.parcel (⟨_,h⟩,0)).toClear.holds

theorem hold_packet (p : x.Parcel) : x.st.Holds p.val.box :=
  have h : (leaf (x.yr.resize x.A) x.U x.F x.m).edict.loom.OK _ := p.2
  h.toClear.holds

structure Holds {v : x.To H} (z : x.Buoy l v) : Prop where
  stamp : x.st.Holds z.score.stamp.batch
  stamp' : x.st.Holds z.score.stamp'.batch

variable {x} {v : x.To H} {z : x.Buoy l v}

theorem hold_tick (i) : x.st.Holds (z.base.tick i) :=
  have h : (leaf (x.yr.resize x.B) x.U x.G x.m).edict.loom.OK _ := (z.score.tick i).2
  h.toClear.holds

theorem holds (s : x.b.Stamped z.score.stamp z.score.stamp') : x.Holds z where
  stamp := (s.left.marked (D := ℤ)).toClear.holds
  stamp' := (s.right.marked (D := ℤ)).toClear.holds

theorem Holds.left (h : x.Holds z) {a} (e : x.Seed a) (p) : x.st.Holds (z.P a p) :=
  (h.stamp.mul (x.hold_seed e)).mul (x.hold_packet _)

theorem Holds.right (h : x.Holds z) {w} (e : x.Grow w) (i) : x.st.Holds (z.Q w i) :=
  (h.stamp'.mul (x.hold_grow e)).mul (hold_tick i)

namespace Buoy.Nest
variable {d : Bool} {a w p} (h : z.Nest d a p w)
include h

theorem holds : x.Holds z := Wharf.holds h.stamps

theorem holdL : x.st.Holds (z.P a p) := h.holds.left h.here.grow _

theorem holdR (i) : x.st.Holds (z.Q w i) := h.holds.right h.seed i

theorem holdPool (i) : x.st.Holds (z.pool d a p w i) := by
  cases d
  · exact h.holdL.mul (h.holdR i)
  · exact (h.holdR i).mul h.holdL

