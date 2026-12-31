module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.API
import OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-! # Raw insertion theorem -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw

public theorem API.proved : API := by
  exact @of_tools PIT.Rollout.tools

end OAI.NumberTheory.Langlands.LatticeModifications.StageRightRaw
