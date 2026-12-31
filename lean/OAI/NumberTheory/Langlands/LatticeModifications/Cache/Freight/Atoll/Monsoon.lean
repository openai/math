module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Fathom
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll.Beach
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Parched

/-! Dry earns at static markers; or asynchronous switching. -/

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

variable (d : Bool) (c : Fathom a F s t) (h : b.Nest a s t v w p q)
include h

omit h in
structure Fathom.Dry : Prop where
  here : Freight.Dry (m.station U F) (x.lamp m) (permanent x U F m) s c.static
  there : Freight.Dry (m.station U G) (x.lamp m) (permanent x U G m) t c.moving

abbrev Nest.band (_ : b.Nest a s t v w p q) :=
  b.beach d c.exact_ (cost (x := x.resize A) v p) (a.cost w)

theorem Nest.fore (dry : c.Dry) :
    (stackRoad c.static v.box p.val.box).All ((h.band d c).anchor.Edge (x.lamp m)) :=
  let k := b.left
  (c.static.all_map ..).mpr ((dry.here k.pad k.ne k.good (k.flight k.scale h.reset.here)
    (k.flight h.stamps.left h.here)).mono fun _ g => b.edge d _ _ _ g)

theorem Nest.aft (dry : c.Dry) {z} (seed : a.tube.seed z) (ag : z.ag = w.ag) :
    (h.band d c).Runs c.moving z := by
  refine (Tour.all_eventually l c.moving (fun i {_ _} f =>
    ((h.band d c).moving i).Edge (x.lamp m) ((a.tube.flick z).edge f i))).mpr ?_
  let k := b.right
  filter_upwards [h.reset.there,h.there] with i u v'
  refine (dry.there k.pad k.ne k.good (k.flight k.scale (u.ag seed ag))
    (k.flight h.stamps.right (v'.ag seed ag))).mono ?_
  intro _ _ _ g
  have e : z.width = w.width := congr_arg Aglet.width ag
  change Even _ _ (z.width + _) _ _ at g
  rw [e] at g
  exact b.edge_t d _ _ _ i g

theorem Nest.tracked (dry : c.Dry) :
    (h.band d c).manifest.Path (h.notice c d).raise.deck :=
  let n := { (h.notice c d) with
    c := h.band d c
    path := h.fore d c dry
    runs := h.aft d c dry }
  n.raise.path

omit h in
def monsoon (b : Atoll x U m F G A B r lx ly) : Prop := b.Offers ∨ c.Dry

theorem Nest.collect [GeneralizedBooleanAlgebra Z]
    (count : b.Counts) (m : b.monsoon c) : (h.notice c d).raise.Earns r q :=
  Or.elim m (h.earns c d) fun dry =>
    b.earned d _ _ _ count h.static h.moving (h.tracked d c dry)

