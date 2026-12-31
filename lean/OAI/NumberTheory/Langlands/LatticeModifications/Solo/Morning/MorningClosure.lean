module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Glistens.GlistenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Tocsin.Alarm.AlarmClosure

/-! Closure: brightness and greeting over an excellent palace. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Pair.Illum

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [Reamp.{0}]
  (W : Palace S)

variable [VelocityKit.{0}]

public theorem Morning.proved [W.Excellent] : Morning W := by
  have := Tocsin.Alarm.proved W
  have r := Glistens.proved W
  have m (P : Pulp W) : P.seat.sys.mass = len W.B.R.N :=
    (funext P.turn.mass_eq).trans (Palace.Excellent.mass P.p P.e)
  exact {
    neutralLengths := r.neutral
    attained D := (W.stored D.p D.e).attained
    lengths P := r.lengths P.seat (m P)
    bright P := r.bright P.seat (m P)
    seed P h := (r.bright_plus P.seat (m P) h).2.1
    batteries P h := (r.bright_plus P.seat (m P) h).2.2
    dawn P := r.greeting P.seat (m P) (Tocsin.Alarm.external P)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
