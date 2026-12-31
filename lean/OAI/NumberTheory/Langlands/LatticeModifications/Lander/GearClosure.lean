module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp
import OAI.NumberTheory.Langlands.LatticeModifications.StageClosure

/-! Closure for `Lander.GearUp`. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

theorem gearUpKit : GearUpKit := by
  let := stageKit
  exact
    { equipped := StageKit.equipped
      yawns := fun h r v _ => (StageKit.staged h r v).yawns }

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
