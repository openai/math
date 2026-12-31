module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube

/-! Era flute for Pulse calibration -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {T : Type}


open Stand

structure Flute (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records)
    (l : Filter T) (H : Heart) where
  via : AF (coeff x U m).C H.C
  tick : T → (Stand.test x U F m).Packet
  ok {v w} : Shoot (x.machine m) v w → Prop := (x.garden U F m).Legal

namespace Flute
variable {x : Years K S} {U : UFrame I} {F : Face} {m : S.Records}
variable {l : Filter T} {H : Heart}
variable (a : Flute x U F m l H)

abbrev tube : Tube l H (x.machine m) where
  U := U
  lamps := x.lamp m
  via := a.via
  stamp := (Stand.bill x U F m).stamp.batch
  tick t := (a.tick t).val.box
  seed := (x.garden U F m).Grown
  ok := a.ok

