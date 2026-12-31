module

public import OAI.NumberTheory.Langlands.FlagSeparation
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.MeasuredOp
public import OAI.NumberTheory.Langlands.AbelOp

/-! # Seat criterion for the law conditions -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Pair.Illum

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  (W : Palace S)

structure Glistens : Prop where
  neutral : AllLengths W.B.R.N.op
  lengths (x : Seat W) :
    x.sys.mass = len W.B.R.N → AllLengths (W.hall.globe x.dress).H
  greeting (x : Seat W) :
    x.sys.mass = len W.B.R.N → x.dress.m.wire.External →
    Greeting (f := W.hall.globe x.dress) x.dress.m.wire
  bright_plus (x : Seat W) :
    x.sys.mass = len W.B.R.N → x.sys.Attained →
    (W.hall.globe x.dress).Bright ∧
      (∃ _ : QLinear (W.hall.globe x.dress).H, HasSeed (W.hall.globe x.dress).H) ∧
      BatteryRich (W.hall.globe x.dress).H

theorem Glistens.bright {W : Palace S} (g : Glistens W) (x : Seat W)
    (h : x.sys.mass = len W.B.R.N) (a : x.sys.Attained) :
    (W.hall.globe x.dress).Bright :=
  (g.bright_plus x h a).1

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
