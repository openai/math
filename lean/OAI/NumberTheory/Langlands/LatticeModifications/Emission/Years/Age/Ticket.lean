module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.WidenSouvenir
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

/-!
# Single-price determination from Age
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open PIT _root_.CategoryTheory DG Shuttle
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}

lemma Age.single [Serre.Available.{0}] [TicketLaw] [RoofLaw] [DayLaw] [SealLaw]
    {x : Years K T} {U : UFrame I} {p s d F m} (h : x.Age U p s d F m) :
    ((x.scene U F m).bedplate .direct).Single :=
  h.gift.single fun _ hz => ((h.lights .direct).ready.complete _ hz).direct trivial

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
