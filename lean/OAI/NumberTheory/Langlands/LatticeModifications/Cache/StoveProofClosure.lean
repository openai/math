module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stove
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProof.Combustion
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure

/-! Stove closure: bounded extension -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

attribute [local instance]
  DG.roofLaw Test.pianoLaw Test.tariffLaw Test.operatorLaw

public theorem stoveLaw : StoveLaw := by
  exact ⟨fun h => StoveProof.stove h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
