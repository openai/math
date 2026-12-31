module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bakery
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Voyage
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RawTile
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ParcelProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SeasonClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BaseAir
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.BrookeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rate
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.YachtClosure

/-! # Closure: BakeAPI -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space
open scoped AG.Concrete
variable {R : Roster} [Good (pt R.k)] (S : Shape R)

attribute [local instance]
  landAPI
  crownAPI
  Shape.rateAPI_closed
  seasonAPI
  parcelLaw
  Shape.yachtAPI_closed

open scoped LatticeModifications.Concrete

theorem bakeAPI : BakeAPI S := by
  refine bakeAPI_of_raw ?_ (Shape.eventually_raw_tile S)
  intro O ho T Y hy
  exact Model.climate hy ho

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
