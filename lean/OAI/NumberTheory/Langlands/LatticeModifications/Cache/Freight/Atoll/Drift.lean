module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.RateCard
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Flute.Boarding

/-! Movement across static layer. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}

namespace Atoll
variable {r : Recipe U (x.lamp m) Z} {lx ly}
variable {a : Flute (x.resize B) U G m l H}
variable {b : Atoll x U m F G A B r lx ly}
variable {s t : Stamp (x.machine m)}
variable {v w : Grain (x.machine m).N} {p : Packet (x.resize A) U F m}
variable {q : T → Qty}


open Tube
variable {v' w' : Grain (x.machine m).N} {p' : Packet (x.resize A) U F m}
variable {R : Region (x.machine m)}

structure Drift (b : Atoll x U m F G A B r lx ly) (R : Region (x.machine m))
    (v : Grain (x.machine m).N) (p : Packet (x.resize A) U F m)
    (v' : Grain (x.machine m).N) (p' : Packet (x.resize A) U F m) where
  path : Road (b.box v p) (b.box v' p')
  eq : b.size v p = b.size v' p'
  even : path.All (Even (m.station U F) (x.lamp m) (b.size v p) (permanent x U F m).mark)
  uses : roadUses U R path

variable (d : Bool) (u : b.Drift R v p v' p') (reg : b.Regular a)
    (board : a.Boards R)
include board

theorem Drift.slide (o : b.Order a v p w) :
    a.tube.Slide d (o.port d reg).manifest u.path w := by
  have m : u.path.All ((o.port d reg).anchor.Edge (x.lamp m)) :=
    u.even.mono fun _ h => b.edge d _ _ _ h
  refine (o.port d reg).slide m (o.sails d reg)
    (board.permit.adm o.seed u.uses (m.mono fun _ h => ?_))
  exact ⟨((o.port d reg).anchor.port h.left).trim, ((o.port d reg).anchor.port h.right).trim⟩

variable [GeneralizedBooleanAlgebra Z] (count : b.Counts)

abbrev Drift.slip (o : b.Order a v p w) :
    Slip (b.post a d v p w) (b.post a d v' p' w) :=
  let h := u.slide d reg board o
  h.slip (o.credits d reg count u.eq rfl h.path)

theorem Drift.rides (o : b.Order a v p w) (o' : b.Order a v p w')
    {R' : Region (x.machine m)} (sep : Apart U R R')
    {f : Shoot _ w w'} (hf : f.tape.Uses U R') :
    (u.slip d reg board count o).Rides (u.slip d reg board count o')
      (haul _ f) (haul _ f) :=
  (u.slide d reg board o).haul (u.slide d reg board o') u.uses hf sep

