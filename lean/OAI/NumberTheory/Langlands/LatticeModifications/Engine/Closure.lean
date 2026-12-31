module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.API
import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Showtime
import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.GeoClosure

/-! Closure of the meter engine theorem. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

public theorem api : API := by
  exact @with_geo MeterTree.geoAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Engine

