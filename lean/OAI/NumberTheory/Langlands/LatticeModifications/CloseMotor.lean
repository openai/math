module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flywheel
import OAI.NumberTheory.Langlands.LatticeModifications.SceneMotor
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot.KnotTools
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-! # Flywheel activation -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  PIT.Knot.tools PIT.Rollout.tools

theorem haveFlywheelFactory : FlywheelFactory := by
  exact flywheelFactory

end OAI.NumberTheory.Langlands.LatticeModifications
