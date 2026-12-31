module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Neck
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieSpire
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.LoomClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.EndsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.MatteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LiftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Cutwater
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure

/-! # Neck closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall

variable {R : Roster}

public theorem neckAPI (S : Shape R) : NeckAPI S := by
  have := landAPI S
  have := endsAPI S
  have := loomAPI S
  have := rigMatteAPI S
  open scoped AG.Concrete Concrete in
  exact neck S (Layer.water_valid S)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
