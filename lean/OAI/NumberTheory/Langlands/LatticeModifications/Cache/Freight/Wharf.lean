module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.RateCard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Monsoon
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross

/-! One station endpoint (years, recipe, widths, orientation fixed). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}



structure Wharf (K : Ac.{0}) [Tensor K] (I Z : Type) where
  S : Theme I
  yr : Years K S
  U : UFrame I
  m : S.Records
  r : Recipe U (yr.lamp m) Z
  F : Face
  G : Face
  A : yr.Layouts
  B : yr.Layouts
  lx : Qty → Prop
  ly : Qty → Prop
  b : Atoll yr U m F G A B r lx ly

namespace Wharf
variable (x : Wharf K I Z)

abbrev M := x.yr.machine x.m
abbrev lot : Lot K I := x.yr.harbor x.U x.b.face x.m
abbrev Grain := PIT.Grain x.M.N
abbrev Parcel := Packet (x.yr.resize x.A) x.U x.F x.m
abbrev Grow := (garden (x.yr.resize x.B) x.U x.G x.m).Grown
abbrev Seed := (garden (x.yr.resize x.A) x.U x.F x.m).Grown
abbrev Lamp := x.yr.lamp x.m
abbrev To (H : Heart) := AF (Stand.coeff x.yr x.U x.m).C H.C

structure Score (l : Filter T) where
  stamp : Stamp x.M
  stamp' : Stamp x.M
  tick : T → Packet (x.yr.resize x.B) x.U x.G x.m
  ok {v w} : Shoot x.M v w → Prop


variable {x}

namespace Score
variable (s : x.Score l)

abbrev flute (v : x.To H) : Flute (x.yr.resize x.B) x.U x.G x.m l H :=
  ⟨v, s.tick, s.ok⟩

abbrev P (a : x.Grain) (p : x.Parcel) :=
  pile (x := x.yr.resize x.A) s.stamp a p

abbrev Q (w : x.Grain) (i : T) :=
  pile (x := x.yr.resize x.B) s.stamp' w (s.tick i)

abbrev pool (d : Bool) (a : x.Grain) (p : x.Parcel) (w : x.Grain) (i : T) :=
  joint d (s.P a p) (s.Q w i)

end Score

variable (x)
structure Buoy (l : Filter T) (v : x.To H) where
  score : x.Score l
  c : Fathom (score.flute v) x.F score.stamp score.stamp'
  wind : x.b.monsoon c

variable {x}
namespace Buoy
variable {v : x.To H} (z : x.Buoy l v)

abbrev a := z.score.flute v
abbrev base := z.a.tube
abbrev ovr := z.base.dial z.score.stamp'.batch

abbrev P := z.score.P
abbrev Q := z.score.Q
abbrev pool := z.score.pool

abbrev post := x.b.post z.a
abbrev due := x.b.due z.a
abbrev Nest (d : Bool) (a : x.Grain) (p : x.Parcel) (w : x.Grain) :=
  x.b.Nest z.a z.score.stamp z.score.stamp' a w p (z.due d a p w)

