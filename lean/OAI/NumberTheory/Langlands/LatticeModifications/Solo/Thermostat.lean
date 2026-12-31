module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Caloric

/-!
# Thermal policy

Calibrates swarms at white unary widths: actual or ranked,
any deck. The ranked toll is the same as for income.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}]

class Thermostat (W : Palace S) [W.Installed] : Prop where
  actual (D : Donor W) : (D.plate D.pol).Caloric
  rank {P : Pulp W} {I : Type} {U : UFrame I} {G : Face} {d : Deck U}
      {m : (P.seat.script.theme I).Records} {j : ℕ} :
    P.Viable → P.RankDeck G d m → G.slots = {j} →
    Cuisine.Calories (m.station U G) ((P.seat.years I).lamp m)
      (fun x => Lander.Plate.volume P.t G x / P.vol)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo

