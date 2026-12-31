module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser

import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Bake
import OAI.NumberTheory.Langlands.LatticeModifications.Passkey
import OAI.NumberTheory.Langlands.LatticeModifications.Silk
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Passage

/-!
# Issuing a duty pass

Strong-width appointment at a warm donor. Use the passive passage
and viability plus the wide-angle tour. This doesn't require the
single-donor setup, or compatibility of other appointments: a dress
at the seat and an embedding suffice as in Solo.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
  [W.Installed] [W.Equipped]

namespace Pulp

variable [Reamp.{0}]

private lemma keyed (P : Pulp W) :
    W.hall.Keyed (W.hall.look P.seat.dress) :=
  ((W.silk_actual ..).of_emb P.turn).keyed _

variable [Serre.Available.{0}] [RankQuotients.{0}] [TicketKit]

lemma wideDone (P : Pulp W) {I J : Type} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {w : J → ℝ} (far : b.Far w) :
    P.Done b w :=
  Hallway.fire W.foundryReady.on P.keyed
    (.of_forall fun _ => W.poster_keyed ..) (W.clear_visit _ _ P.turn far)

theorem issue [VelocityKit.{0}] {P : Pulp W} (v : P.Viable) (tempo : Rush.tempo.Valid)
    {pol : P.act.Polished}
    (warm : (P.plate pol).Warm (W.bg.fuel S)) :
    P.Duty pol where
  toAwake := P.awake_of_entertains v P.keyed.key.shiny.toReady warm (P.entertains P.wideDone)
  warm := warm
  tempo := tempo
  done := P.wideDone
  ignited far := Hallway.Done.ignited (P.wideDone far)

end Pulp

theorem desk [Reamp.{0}] [Serre.Available.{0}] [RankQuotients.{0}] [TicketKit]
    [VelocityKit.{0}] [Dresser]
    (tempo : Rush.tempo.Valid)
    (warm : ∀ D : Donor W, (D.plate D.pol).Warm (W.bg.fuel S)) :
    Desk W where
  selfService D := D.selfService _ (warm _)
  duty v := Pulp.issue v tempo (warm _)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
