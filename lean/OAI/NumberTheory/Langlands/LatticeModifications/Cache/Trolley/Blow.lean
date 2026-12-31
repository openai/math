module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Flute
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Lease

/-! Canonical piers of a trolley -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley

open Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {T : Type}


variable {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
variable {h : Perch x U F G m} {M : Type} (d : Trolley h M)
variable {l : Filter T} {H : Heart} {D : x.Layouts}

abbrev pierY (a : Flute (x.resize D) U G m l H)
    (v : h.seed) (p : h.tX.Packet) : a.tube.Pier M :=
  a.tube.pier d.recipe false (wx (x := x) h v p) d.sat fun t =>
    v.grain.width + p.val.tag.width + (d.moon.width + (a.tick t).val.tag.width)

abbrev pierX (a : Flute (x.resize D) U F m l H)
    (v : h.seed) (q : h.tY.Packet) : a.tube.Pier M :=
  a.tube.pier d.recipe true (d.wy q) v.grain fun t =>
    v.grain.width + (a.tick t).val.tag.width + (d.moon.width + q.val.tag.width)
