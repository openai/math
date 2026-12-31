module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Clean
public import OAI.NumberTheory.Langlands.LatticeModifications.StageAPI

/-! # Cleaning -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]

theorem Atrium.clean_of_opening [Rates.StageAPI.{0}]
    (W : Atrium S) [W.Opening] : W.Clean := by
  refine ⟨fun p => Rates.StageAPI.sweep (W.rigorous p) ?_⟩
  intro C _ _ _ _ _ _ _ x hx
  obtain ⟨q, h, hq, runs⟩ := W.represented p hx
  exact ⟨q, hq, h.toValid, runs⟩

end OAI.NumberTheory.Langlands.LatticeModifications
