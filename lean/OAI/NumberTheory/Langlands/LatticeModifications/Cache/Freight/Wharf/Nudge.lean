module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Hook
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.EvenTill
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Dance

/-! Wharf slip patterns, for auxiliary proxy replacement or for seed/tester/moon variation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


namespace Wharf
variable {x : Wharf K I Z}
variable {a b w v : x.Grain} {p q : x.Parcel}

abbrev Fife (x : Wharf K I Z) (l : Filter T) (H : Heart) :=
  Flute (x.yr.resize x.B) x.U x.G x.m l H

variable (u : x.Fife l H) (d : Bool)

structure On (x : Wharf K I Z) (a : x.Grain) (p : x.Parcel) : Prop where
  seed : x.Seed a
  hot : x.lx (x.b.size a p)

theorem On.order (h : x.On a p) (g : x.Grow w) :
    x.b.Order u a p w := ⟨h.hot,h.seed,g⟩

structure NudgeS (w v : x.Grain) where
  slip {a : x.Grain} {p : x.Parcel} (h : x.On a p) : Slip (x.b.post u d a p w) (x.b.post u d a p v)
  rides {a b : x.Grain} {p q : x.Parcel} (h : x.On a p) (j : x.On b q) {f : x.Belt a p b q} : x.Spins f →
    (slip h).Rides (slip j) (toll (belt f) w) (toll (belt f) v)

structure NudgeT (a : x.Grain) (p : x.Parcel) (b : x.Grain) (q : x.Parcel) where
  slip {w : x.Grain} (h : x.Grow w) : Slip (x.b.post u d a p w) (x.b.post u d b q w)
  rides {w v : x.Grain} (h : x.Grow w) (j : x.Grow v) {f : Shoot x.M w v} : x.Runs f →
    (slip h).Rides (slip j) (haul _ f) (haul _ f)


variable [GeneralizedBooleanAlgebra Z] {u} {R : Region x.M}

structure Calm (u : x.Fife l H) (R : Region x.M) : Prop where
  reg : x.b.Regular u
  count : x.b.Counts
  left : Aboard (x.m.station x.U x.F) x.Lamp
  right : Aboard (x.m.station x.U x.G) x.Lamp
  board : u.Boards R
  bank : BankZone x.U R

variable (z : Calm u R)

abbrev Calm.nudgeS [TowKit] (c : Waltz u R w v) (sep : Apart x.U x.fieldZ R) :
    NudgeS u d w v where
  slip h := c.slip d z.reg z.right z.count (h.order _ c.orbit.ends.1.1)
  rides _ _ _ hf := c.rides d z.reg z.right z.count _ _ sep (hf.uses _)

abbrev Calm.nudgeT (h : x.On a p) (c : x.b.Drift R a p b q) (sep : Apart x.U R x.gardenZ) :
    NudgeT u d a p b q where
  slip g := c.slip d z.reg z.board z.count (h.order _ g)
  rides _ _ := c.rides d z.reg z.board z.count _ _ sep


include z

theorem Calm.getS [TowKit] (sep : Apart x.U x.fieldZ R) (hw : x.Grow w) (hv : x.Grow v)
    (ag : w.ag = v.ag) (mass : rank x.M x.U w.box = rank x.M x.U v.box) :
    Nonempty (NudgeS u d w v) :=
  let c := (sameWaltz z.board z.bank hw hv ag mass).some
  ⟨z.nudgeS d c sep⟩

theorem Calm.getT [Haul.Ready] [Crosswind] (sep : Apart x.U R x.gardenZ)
    (h : x.On a p) (j : x.Seed b)
    (e : x.b.size a p = x.b.size b q)
    (mass : x.b.tollWeight a p = x.b.tollWeight b q) :
    Nonempty (NudgeT u d a p b q) :=
  let c := (even_till z.bank z.left h.seed j h.hot e mass).some
  ⟨z.nudgeT d h c sep⟩

