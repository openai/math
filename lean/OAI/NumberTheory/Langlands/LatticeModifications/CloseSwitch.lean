module

public import OAI.NumberTheory.Langlands.LatticeModifications.Switchgear
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMotor
import OAI.NumberTheory.Langlands.LatticeModifications.SwitchTracks
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-! # Closure obligation (Switch) -/

@[expose] public section

noncomputable section


/-!
See SwitchTracks, Motor. Needs CastLaw.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  haveFlywheelFactory PIT.openWater haveCastLaw

theorem haveSwitchgear : SwitchgearAPI := by
  exact switchgear

end OAI.NumberTheory.Langlands.LatticeModifications
