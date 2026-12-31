module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw

/-! # Sweep law for the actual fleet -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Atrium
variable (W : Atrium S)

class Clean : Prop where
  sweep (p) : (W.fleet p).SweepLaw.{0}

theorem sweep [W.Clean] (p) : (W.fleet p).SweepLaw.{0} :=
  Clean.sweep (W := W) p

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
