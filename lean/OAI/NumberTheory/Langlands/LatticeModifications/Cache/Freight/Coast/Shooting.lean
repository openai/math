module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Flute
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Keels
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationRise

/-! Rising tape in a tick. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}


variable {v w : Grain (x.machine m).N} {R : Region (x.machine m)}
variable {f : Shoot (x.machine m) v w}
open Tube

theorem Coast.shooting [TowKit] (b : Coast x U F m)
    (a : Flute x U F m l H) (i : T) (k : Aboard (m.station U F) (x.lamp m))
    (e : v.width = w.width)
    (c : rank (x.machine m) U v.box = rank (x.machine m) U w.box)
    (v' : a.tube.seed v) (w' : a.tube.seed w)
    (hot : F.White (v.width + (a.tick i).val.tag.width))
    (rise : f.Rises U R)
    :
    Even (m.station U F) (x.lamp m) (v.width + (a.tick i).val.tag.width)
      (permanent x U F m).mark (a.tube.tap f i) := by
  have d := b.flight b.scale (b.reset v' hot)
  rw [e] at hot
  exact d.rise k (b.flight b.scale (b.reset w' hot)) e c rise.width
    (f := f.tape) rise.glides
