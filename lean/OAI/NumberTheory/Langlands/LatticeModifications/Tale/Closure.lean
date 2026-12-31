module
public import OAI.NumberTheory.Langlands.LatticeModifications.Unit
import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Scroll
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Threaded
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-! # Activation for Tale -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale

public theorem API.proved : API := by
  have := PIT.Rollout.tools
  have := haveCanvasLaw
  exact scroll

public theorem Golden.proved : Golden := by
  have := PIT.Rollout.tools
  have := haveCanvasLaw
  exact leaf

public theorem Threaded.proved : Threaded := by
  have := PIT.Rollout.tools
  have := haveCanvasLaw
  exact @threaded _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
