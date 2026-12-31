module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Season
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Growing
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure

/-! # Closure: SeasonAPI -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} (S : Shape R)

attribute [local instance]
  landAPI
  crownAPI

open scoped AG.Concrete Concrete

theorem seasonAPI : SeasonAPI S := by
  apply seasonAPI_of_climate
  intro O ho T Y hy
  exact Model.climate hy ho

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
