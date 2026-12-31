module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.API
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Harvest
import OAI.NumberTheory.Langlands.LatticeModifications.Spring.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay

/-! # Activation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow

public theorem API.proved : API := by
  have := Spring.canvas
  have := Spring.cast
  have := DayLaw.proved
  exact api

end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
