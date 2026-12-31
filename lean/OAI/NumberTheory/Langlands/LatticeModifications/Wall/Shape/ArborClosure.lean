module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborAPI

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Combine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Derive
import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HarnessEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FringeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure

/-!
Closure of Arbor price positivity and tiling.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped AG.Concrete Concrete

attribute [local instance]
  Hasse.flagAPI Hasse.powersAPI panelBillAPI AG.ampleAPI

theorem Shape.arborLaw : Shape.ArborLaw := by
  intro R S
  have := Shape.Arbor.pollen R
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  exact Shape.Arbor.eventually_rooted S (Shape.Arbor.passportOf R)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
