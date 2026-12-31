module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Buoy.Nest.WharfNest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.BackSale
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Bazaar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Claim

/-! A pair of charges around a lens. Geometry: two wharves, two dial pairs, literal annual strip on the dynamic axis. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


open Projector

variable {x : Wharf K I Z} {y : Wharf K J Z} {π : x.U.Branch y.U}
variable {P : Projector x.lot y.lot π}

abbrev diveL (h : P.Plugged) : x.To (Flash.combined π y.lot.H) := h.flash.left
abbrev diveR (_ : P.Plugged) : y.To (Flash.combined π y.lot.H) := Flash.right π y.lot.H

structure Airship (P : Projector x.lot y.lot π) (l : Filter T) where
  plug : P.Plugged
  X : x.Buoy l (diveL plug)
  Y : y.Buoy l (diveR plug)
  gate : Gate X.base Y.base
  band : P.Band
  stamp : Strip band X.score.stamp'.batch Y.score.stamp'.batch
  tick : ∀ i, Strip band (X.base.tick i) (Y.base.tick i)

namespace Airship
variable (k : Airship P l)

abbrev left (_ : Airship P l) (w : CoreGrain K I) : x.Grain := x.lot.grain w
abbrev right (_ : Airship P l) (w : CoreGrain K I) : y.Grain := y.lot.grain (rep π.base w)

abbrev wave (w : CoreGrain K I) (i : T) :
    Strip k.band (k.X.Q (k.left w) i) (k.Y.Q (k.right w) i) :=
  stackStrip k.stamp w (k.tick i)

abbrev high (w : CoreGrain K I) := k.X.base.Ok (k.X.Q (k.left w))

def code {w} (h : k.high w) :
    Contract (k.X.ovr.rate (k.left w)) (k.Y.ovr.rate (k.right w)) where
  live i := Wise x.lot (k.X.Q (k.left w) i)
  high := h
  act i := bazaar k.plug (k.wave w i)

abbrev Leaf (a : x.Grain) (p : x.Parcel) (a' : y.Grain) (p' : y.Parcel) :=
  Strip k.band (k.X.P a p) (k.Y.P a' p')

structure Ready [GeneralizedBooleanAlgebra Z] : Prop where
  admits (w) : x.Grow (k.left w) → y.Grow (k.right w)
  rich : RichAux x.lot
  bank : BankZone x.U k.X.c.R
  sale {a p a' p'} (w : k.Leaf a p a' p') : LowSale w k.X.c.R k.Y.c.R
  tuned {w} (g : x.Grow (k.left w)) (h : k.high w) :
    Through k.gate k.X.c.moving k.Y.c.moving (k.code h)
  cross : Tide.Cross k.plug x.b.wide x.r y.r
  count : x.b.Counts
  count' : y.b.Counts

variable {k}

structure Held (d : Bool) {a p a' p'} (f : k.Leaf a p a' p') (w : CoreGrain K I) : Prop where
  front : k.X.Nest d a p (k.left w)
  back : k.Y.Nest d a' p' (k.right w)
  cost : ∀ᶠ i in l, k.X.due d a p (k.left w) i = k.Y.due d a' p' (k.right w) i

