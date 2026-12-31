module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Thermal
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine.Pool
import OAI.NumberTheory.Langlands.Price.RelationClosure
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Thermal closure
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

public theorem thermal : Thermal := by
  let := Price.relationAPI_closed
  let := Price.brody_closed
  exact Brine.bath

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
