module

public import OAI.NumberTheory.Langlands.Probe.TowerAPI
import OAI.NumberTheory.Langlands.Probe.AscentBuild
import OAI.NumberTheory.Langlands.Probe.StepSector

/-!
# Price on Milnor limit: closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

theorem tower : TowerAPI := tower_of_ascent ascent

end OAI.NumberTheory.Langlands.Probe
