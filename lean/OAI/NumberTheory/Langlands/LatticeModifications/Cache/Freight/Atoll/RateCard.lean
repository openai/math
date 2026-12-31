module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Beach
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Ripple

/-! Canonical width of a joint order under the two orientations. -/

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

abbrev size (_ : Atoll x U m F G A B r lx ly)
    (v : Grain (x.machine m).N) (p : Packet (x.resize A) U F m) :=
  cost (x := x.resize A) v p

abbrev box (_ : Atoll x U m F G A B r lx ly)
    (v : Grain (x.machine m).N) (p : Packet (x.resize A) U F m) :=
  pile (x := x.resize A) (permanent x U F m) v p

abbrev due (b : Atoll x U m F G A B r lx ly)
    (a : Flute (x.resize B) U G m l H)
    (d : Bool) (v : Grain (x.machine m).N) (p : Packet (x.resize A) U F m)
    (w : Grain (x.machine m).N) :=
  if d then fun i => a.cost w i + b.size v p
  else fun i => b.size v p + a.cost w i

abbrev post (b : Atoll x U m F G A B r lx ly)
    (a : Flute (x.resize B) U G m l H)
    (d : Bool) (v : Grain (x.machine m).N) (p : Packet (x.resize A) U F m)
    (w : Grain (x.machine m).N) :=
  a.tube.pier r d (b.box v p) w (b.due a d v p w)

structure Regular (b : Atoll x U m F G A B r lx ly)
    (a : Flute (x.resize B) U G m l H) : Prop where
  ok : a.via.Exact
  high {w : Grain (x.machine m).N} : a.tube.seed w → ∀ᶠ i in l, ly (a.cost w i)

structure Order (b : Atoll x U m F G A B r lx ly)
    (a : Flute (x.resize B) U G m l H) (v : Grain (x.machine m).N)
    (p : Packet (x.resize A) U F m)
    (w : Grain (x.machine m).N) : Prop where
  hot : lx (b.size v p)
  here : (garden (x.resize A) U F m).Grown v
  seed : a.tube.seed w


variable (d : Bool) (reg : b.Regular a) (o : b.Order a v p w)
include reg o

theorem Order.nest :
    b.Nest a (permanent x U F m) (permanent x U G m) v w p (b.due a d v p w) where
  static := o.hot
  seed := o.seed
  moving := (reg.high o.seed).mono fun _ h => ⟨h, by cases d; rfl; exact add_comm _ _⟩
  stamps := b.stamped
  here := b.left.reset o.here (b.wl o.hot)
  there := (reg.high o.seed).mono fun _ h => b.right.reset o.seed (b.wr h)

abbrev Order.port (_ : b.Order a v p w) :=
  b.beach d reg.ok (b.size v p) (a.cost w)

theorem Order.anchor :
    (o.port d reg).anchor.node (b.box v p) :=
  ((o.nest d reg).wallet reg.ok).here

theorem Order.sails : (o.port d reg).sails w :=
  ((o.nest d reg).wallet reg.ok).there

variable [GeneralizedBooleanAlgebra Z]
theorem Order.credits {v' w' : Grain (x.machine m).N} {p'} {u t : Parcel T (x.machine m)}
    (count : b.Counts) {i : a.tube.obj u ≅ a.tube.obj t}
    (esize : b.size v p = b.size v' p') (ew : w.width = w'.width)
    (path : (o.port d reg).manifest.Path i) :
    Earn (a.tube.collateral r (b.due a d v p w) u)
      (a.tube.collateral r (b.due a d v' p' w') t) i := by
  have e : a.cost w = a.cost w' := by unfold Flute.cost cost; rw [ew]
  have e' : b.due a d v p w = b.due a d v' p' w' := by unfold due; rw [esize,e]
  rw [← e']
  exact b.earned d reg.ok _ _ count o.hot (o.nest d reg).moving path
