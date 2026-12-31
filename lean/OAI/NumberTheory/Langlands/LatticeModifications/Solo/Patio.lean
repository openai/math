module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Motion

/-!
# Patio service

A second policy (alongside Desk). Gives keyed permission, and fluidity
at viable appointments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}]

class Patio (W : Palace S) : Prop where
  keyed (P : Pulp W) : W.hall.Keyed (W.hall.look P.seat.dress)
  fluid {P : Pulp W} {I : Type} {U : UFrame I} {g : Face} {d : Deck U}
      {m : (P.seat.script.theme I).Records} :
    P.Viable → P.RankDeck g d m →
    ∃ vol, Positive U m.kit g m.scale ((P.seat.years I).machine m).book
      (fun i => ((P.seat.years I).lamp m i).cost) vol ∧
      ∀ w, g.White w → 0 < vol (fun c => w c)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
