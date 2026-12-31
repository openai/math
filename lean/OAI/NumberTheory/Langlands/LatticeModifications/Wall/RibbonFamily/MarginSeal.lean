module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Outlines

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.MarginProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crown
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ModelClosure

/-! Margin closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily

open scoped AG.Concrete Concrete

public theorem margin {R : Roster} (S : Shape R) : Margin S := by
  have := AG.chartDim R.k
  have := AG.chowField R.k R.p
  have := landAPI S
  have := crownAPI S
  exact proveMargin S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily
