module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Install
public import OAI.NumberTheory.Langlands.LatticeModifications.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong

/-! # A palace prepared with the opening and equipment laws -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Palace
variable (W : Palace S)

class Prepared : Prop where
  opening : W.Opening
  equipped : W.Equipped
  installed : W.Installed
  stocked : W.Stocked

attribute [instance] Prepared.opening Prepared.equipped Prepared.installed Prepared.stocked

end Palace
end OAI.NumberTheory.Langlands.LatticeModifications
