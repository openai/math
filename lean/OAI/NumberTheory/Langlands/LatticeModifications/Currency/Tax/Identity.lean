module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Lodge
import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AFBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

variable (S : Ac.{0}) [Tensor S] [Abel S] [Measured S]

/-- No change of wire system. -/
abbrev Tax.id : Tax S S :=
  ⟨TFun.id S, AF.scales_id S⟩

variable {S}

@[simp] theorem Tax.id_liftCut {X Y : S} (U : Sb (X ⊗ₒ Y)) : (Tax.id S).liftCut U = U := by
  change (aid _).pull ((AF.id S).sub U) = _
  rw [Mor.aid_pull, AF.id_sub]

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
