module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.LowShuttle
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BonanzaClosure

/-!
# Ridge activation

`Tide.line` via Bonanza (see `BonanzaClosure` for status).
`Ridge.low_shuttle` unary Shuttle variant, no dependency on the renewal upgrade.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

variable [Serre.Available.{0}]

theorem Tide.line : Tide.Line := by
  let : Bonanza := bonanza
  exact Ridge.line_of_bonanza

theorem Ridge.low_shuttle : Ridge.LowShuttle := by
  exact Ridge.shuttle_solver

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
