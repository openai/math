module

public import OAI.NumberTheory.Langlands.Search.LowerResults.LowerApi
import OAI.NumberTheory.Langlands.Search.Tile.AsymEnd
import OAI.NumberTheory.Langlands.Search.Tile.CostEnd

/-! Closure of the `LowerResults` block. -/

namespace OAI.NumberTheory.Langlands.Search

public theorem lowerResults : LowerResults := by
  exact Tile.lower_of_scheduling Tile.scheduling

end OAI.NumberTheory.Langlands.Search
