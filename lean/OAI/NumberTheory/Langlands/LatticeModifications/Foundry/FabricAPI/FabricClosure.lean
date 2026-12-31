module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FabricAPI.FabricAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.FabricProof
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.CategoryTheory.Langlands.DenseClosure

/-! # Closure: FabricAPI -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Foundry

open CategoryTheory.Langlands

theorem FabricAPI.proved : FabricAPI := by
  exact @fabricAPI HasWireRealizations.proved actionRealization Dust.chartKit Dust.furnaceKit

end OAI.NumberTheory.Langlands.LatticeModifications.Foundry
