module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp

/-!
# Externality of seat wires on a practiced palace
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tocsin

open scoped Ac

open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]

/-- A seat appointed at an actual donor has external neutral wires. -/
class Alarm (W : Palace S) : Prop where
  external (P : Solo.Pulp W) : P.seat.dress.m.wire.External

end OAI.NumberTheory.Langlands.LatticeModifications.Tocsin
