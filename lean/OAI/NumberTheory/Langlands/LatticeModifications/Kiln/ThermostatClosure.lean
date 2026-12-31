module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Thermostat
import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.ThermalGate
import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Quote
import OAI.NumberTheory.Langlands.RotorKit
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-!
# Thermostat closure
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

public theorem thermostatClosure : Thermostat := by
  let := semiRotorKit.{0,0}
  let := rotorKit.{0,0}
  let := Mirror.mirrorKit
  let := Dust.chartKit
  exact thermostat

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
