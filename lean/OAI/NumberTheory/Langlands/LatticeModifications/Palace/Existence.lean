module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.LatticeModifications.Spine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.PlaceTowerComp

/-! # An installation over any field setup -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F]
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

theorem Palace.existence (S : FieldSetup F) :
    ∃ W : Palace S, W.Excellent := by
  obtain ⟨B, h⟩ := HaveBase.valid
  obtain ⟨P⟩ := (inferInstance : Nonempty PlaceTower)
  obtain ⟨W, _, _, h⟩ := Palace.exists_excellent S B P
  exact ⟨W, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications
