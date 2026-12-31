module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Hours

/-!
# Warranty payroll
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Lander

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}]

class Payroll (W : Palace S) : Prop where
  warranty (D : Donor W) : D.act.Warranty W.shop D.l (W.fleet D.p)
  slot (D : Donor W) : (warranty D).tape.Slot (W.fleet D.p)

namespace Donor

variable {W : Palace S} [Payroll W]

abbrev tape (D : Donor W) := (Payroll.warranty D).tape

lemma slot (D : Donor W) : D.tape.Slot (W.fleet D.p) := Payroll.slot D

end Donor
end OAI.NumberTheory.Langlands.LatticeModifications.Solo
