module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.VoltageAPI.Vchg

import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Static
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Swap

/-! Static voltages -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

theorem voltageAPI : VoltageAPI := by
  exact @prove_voltage Exchange.swapAPI

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
