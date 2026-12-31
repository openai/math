module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
import OAI.NumberTheory.Langlands.LatticeModifications.Gleam
import OAI.NumberTheory.Langlands.Trails
import OAI.NumberTheory.Langlands.DG.DeepClose

/-! # Prism closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem havePrismLaw : PrismLaw := by
  exact @gleam (@Probe.patchAPI DG.moritaLaw DG.vertexLaw)

end OAI.NumberTheory.Langlands.LatticeModifications
