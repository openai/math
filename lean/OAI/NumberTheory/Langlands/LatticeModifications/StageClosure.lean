module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorStage
import OAI.NumberTheory.Langlands.LatticeModifications.StageProof
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-! Closure for `VendorStage`. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

theorem stageKit : StageKit := by
  exact @stageKit_of Dust.chartKit actionRealization

end OAI.NumberTheory.Langlands.LatticeModifications
