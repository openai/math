module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Clean
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StageAPI.Finish
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Sweep

/-! # Cleaning any opened atrium -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F]
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

theorem Atrium.cleaned {S : FieldSetup F} (W : Atrium S) [W.Opening] : W.Clean := by
  have : Rates.StageAPI.{0} := Rates.StageAPI.closed
  exact W.clean_of_opening

end OAI.NumberTheory.Langlands.LatticeModifications
