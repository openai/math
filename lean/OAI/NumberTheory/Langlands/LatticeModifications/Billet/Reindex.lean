module

public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Exhibit

/-!
Reindex a lineup or exhibit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

variable {α : Type}

abbrev Lineup.reindex (L : Lineup W R) (u : α → R) : Lineup W α where
  a := L.a
  seat := L.seat
  donor i := L.donor (u i)
  turn i := L.turn (u i)
  neutral i := L.neutral (u i)

variable {L : Lineup W R} {m : L.Seal}

abbrev Exhibit.reindex (e : Exhibit L m) (u : α → R) : Exhibit (L.reindex u) m where
  A := e.A
  s := e.s
  market := e.market
  map i := e.map (u i)
  mask i := e.mask (u i)
  request i := e.request (u i)

omit [VelocityKit] [Serre.Available] in
lemma Exhibit.Good.reindex {e : Exhibit L m} (good : e.Good) (u : α → R) :
    (e.reindex u).Good :=
  ⟨good.tides,good.proper,fun i => good.window (u i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Billet
