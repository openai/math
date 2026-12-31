module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Glistens.Glisten

/-!
# Horizontal law conditions in the single-donor setting

`bright`: inertia and law kit for the horizontal actor of any pulp
with attained passive seat. `attained`: the `single` constructor has
that property. `dawn`: coefficient greeting from neutral wires.
This does **not** itself assert horizontal coefficient comparison
`TFun.HC`, which, at places assuming it, must be supplied separately.

For the identity coefficient invitation (without that hypothesis)
`.Bright` already gives the greeting ingredients.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Pair.Illum

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  (W : Palace S)

class Morning : Prop where
  neutralLengths : AllLengths W.B.R.N.op
  attained (D : Donor W) : D.out.sys.Attained
  lengths (P : Pulp W) : AllLengths (W.hall.globe P.seat.dress).H
  bright (P : Pulp W) (h : P.seat.sys.Attained) :
    (W.hall.globe P.seat.dress).Bright
  seed (P : Pulp W) (h : P.seat.sys.Attained) :
    ∃ _ : QLinear (W.hall.globe P.seat.dress).H, HasSeed (W.hall.globe P.seat.dress).H
  batteries (P : Pulp W) (h : P.seat.sys.Attained) :
    BatteryRich (W.hall.globe P.seat.dress).H
  dawn (P : Pulp W) :
    Greeting (f := W.hall.globe P.seat.dress) P.seat.dress.m.wire

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
