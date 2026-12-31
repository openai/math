module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Plate

/-! The palace hosts literal-recipe festivals. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open ArithmeticIntersections Arith

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]

def Galley (W : Palace S) : Prop :=
  ∀ p, S.Strong p → ∀ e (l : S.Scope p), ∃ h : (W.act p e).Polished,
    Festival ((W.act p e).plate h W.shop l) (W.bg.fuel S)

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
