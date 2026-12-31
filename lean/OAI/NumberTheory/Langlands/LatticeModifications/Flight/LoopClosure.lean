module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.LoopAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.OrbitAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Lift
import OAI.NumberTheory.Langlands.Probe.Closure

/-! Periodic exactness closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight

public theorem LoopAPI.proved : LoopAPI := by
  exact loopAPI

public theorem OrbitAPI.proved : OrbitAPI := by
  exact orbitAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Flight
