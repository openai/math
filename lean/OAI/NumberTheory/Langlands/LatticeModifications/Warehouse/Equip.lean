module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Shop.Official

/-! # The neutral equipment -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun]

namespace Warehouse

variable (W : Warehouse S)

/-- Equipment laws independent of the actual deployments. -/
class Equipped : Prop where
  small0 : W.M0.Small (len W.B.R.N)
  rich0 : W.M0.Rich (len W.B.R.N)
  rank : W.foundry.rank = fun X => len W.B.R.N X.unop
  ready : W.foundry.Ready
  official : W.shop.Official

variable [W.Equipped]

theorem small0 : W.M0.Small (len W.B.R.N) := Equipped.small0
theorem rich0 : W.M0.Rich (len W.B.R.N) := Equipped.rich0
theorem rank_eq : W.foundry.rank = fun X => len W.B.R.N X.unop := Equipped.rank
theorem foundryReady : W.foundry.Ready := Equipped.ready
theorem official : W.shop.Official := Equipped.official

theorem small : W.M.Small W.foundry.rank := by
  rw [W.rank_eq]
  exact W.small0

theorem rich : W.M.Rich W.foundry.rank := by
  rw [W.rank_eq]
  intro X h
  obtain ⟨i, ⟨e⟩⟩ := W.rich0 X.unop h
  exact ⟨i, ⟨e.symm.op⟩⟩

end Warehouse
end OAI.NumberTheory.Langlands.LatticeModifications
