module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner

/-! # Festival installation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]

namespace Vestibule

theorem seed_world [HeadlinerAPI] (S : FieldSetup F)
    (B : Base) [B.Valid] [SlopeTensor B.R] [GroupingKit B.R] (P : PlaceTower) :
    ∃ W : Vestibule S, W.B = B ∧ W.P = P ∧ ∃ _valid : W.B.Valid, W.f.Headliner := by
  obtain ⟨K, R, f, h⟩ := HeadlinerAPI.present B P
  obtain ⟨_, _, _, a, _⟩ := h.tickets
  exact ⟨⟨B, P, K, R, f, fun p => (a p).central⟩, rfl, rfl, (inferInstance : B.Valid), h⟩

end Vestibule
end OAI.NumberTheory.Langlands.LatticeModifications
