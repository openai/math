module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Spigot
public import OAI.NumberTheory.Langlands.LatticeModifications.Batteries
public import OAI.NumberTheory.Langlands.LatticeModifications.Warehouse.Equip
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FabricAPI.FabricAPI

/-! # Adding the neutral equipment -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun]

namespace Vestibule

variable [LimitsAPI] [DiagonalAPI] [Transverse.FlagAPI]
  [Slots.Kit.{0, 0}] [Foundry.FabricAPI]
variable (W : Vestibule S)
variable [W.B.R.Trimmed] [W.B.R.DiagNRet]

/-- The equipment can always be added. -/
theorem equip
    (sizes : ∀ t : ℝ, 0 ≤ t → ∃ X, len W.B.R.N X = t)
    (lib : ∀ w, (W.bg.lib S).Strong w) :
    ∃ V : Warehouse S, V.toVestibule = W ∧ V.Equipped := by
  obtain ⟨flags, flagsOp⟩ := Transverse.FlagAPI.both W.B.R sizes
  have supply := W.B.R.spigot_supply sizes
  obtain ⟨g, s, r, ready, official⟩ := Foundry.FabricAPI.make W.bg S (len W.B.R.N)
    (Spigot.len_isRank_op _) (len_tUnit _) supply.2 lib flags flagsOp
  obtain ⟨Ω, M0, small, rich⟩ := rich_pack W.B.R.N
  exact ⟨⟨W, Ω, M0, g, s⟩, rfl, small, rich, r, ready, official⟩

end Vestibule
end OAI.NumberTheory.Langlands.LatticeModifications
