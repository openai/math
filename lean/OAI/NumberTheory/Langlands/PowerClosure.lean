module

public import OAI.NumberTheory.Langlands.CFT.World
import OAI.NumberTheory.Langlands.PowerLaw

/-!
Local CFT power law input.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

theorem localPowerLaw : CFT.Local.PowerLaw := by
  intro K _ _ p hp
  exact powQ_local K hp.pos

end OAI.NumberTheory.Langlands
