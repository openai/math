module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under

/-!
# Viability: passive credentials for an appointment

Stationary eligibility to make a visit, irrespective of the particular
era width and deck that will be used. Active transfers will use the same
appointment's turn.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Pulp

variable (P : Pulp W)

/-- Passive specialization for dropping a deck to the appointment. -/
abbrev cable (b : U.Branch V) :
    (P.seat.script.theme I).Cable (P.script.theme J) :=
  Tender.cable S (fun i =>
    WireSys.facet (b.over i) (fun _ => P.turn.spec))

variable [VelocityKit.{0}]

abbrev target (J : Type) : (P.script.theme J).Patch :=
  fun _ => P.act.ask P.t

theorem target_fueled (V : UFrame J) :
    (P.target J).Fueled V (W.bg.fuel S) (fun _ => P.t.sched) :=
  .of_forall fun _ => rfl

structure Viable : Prop extends P.Fits where
  can {I : Type} {U : UFrame I} {d : Deck U} :
    d.Under P.face → Agenda.Can (P.patch I).agenda d
  passage {I J : Type} {U : UFrame I} {V : UFrame J}
      (b : U.Branch V) {d : Deck U} :
    d.Under P.face → (P.cable b).Passage b d (P.patch I) (P.target J)

end Pulp
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
