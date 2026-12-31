module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Build
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Billow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.AnchorClosure

/-! Closure: `buildAPI`. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

public theorem buildAPI (R : Roster) : BuildAPI R := by
  have := AG.chartedAPI R.k
  have : ∀ S : Shape R, LandAPI S := landAPI
  open scoped AG.Concrete Concrete in
    exact billow R

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
