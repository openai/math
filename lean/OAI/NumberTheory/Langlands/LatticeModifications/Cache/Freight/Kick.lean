module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tariff

/-! Deterministic stamp tariff -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]

open Tube
variable (U : UFrame I) (L : Lamps M)

def switchMeter (v x : Batch M.N) : Tour.Model (Tape M) (bowl U L).C where
  obj s := meal U L (stack s v x)
  edge f := mealMap U L ((f.wr v).wr x)

variable {s r : Batch M.N}

def kick (k : Road s r) (v x : Batch M.N) :
    Mor (meal U L (stack s v x)) (meal U L (stack r v x)) :=
  k.fee (switchMeter U L v x)

namespace Tube
variable {a : Tube l H M} {k : Road s r} {v : Grain M.N}

theorem Plug.track_kick (h : a.Plug k v) (w : a.Warm k (a.flick v)) :
    Track h.iso.hom (fun t => a.via.map (kick a.U a.lamps k v.box (a.tick t))) :=
  a.track_fee k _ w

theorem Plug.track_inv (h : a.Plug k v) (w : a.Warm k (a.flick v)) :
    Track h.iso.inv (fun t => a.via.map (kick a.U a.lamps k.symm v.box (a.tick t))) :=
  a.track_fee k.symm _ w

