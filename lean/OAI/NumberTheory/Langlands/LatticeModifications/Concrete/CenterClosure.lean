module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radium
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.SurchargeProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.DescentClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.CartierProof
import OAI.NumberTheory.Langlands.AG.EQC.BudgetGraph
import OAI.NumberTheory.Langlands.AG.Concrete.TilesClosure
import OAI.NumberTheory.Langlands.AG.Concrete.WingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Buoying
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ignition
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Moonrise
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.FluorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.FrillClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TrimClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MorningClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.KiteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteDaybreak

/-!
# Polygon centers

Closure: calibrating and pricing the two-wing model on a polygon mosaic.
Relative assembly in `Wall.Shape.Center.Moonrise`, `Ignition`.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG Wall Space
open scoped AG.Concrete

attribute [local instance]
  idealTestAPI cartierAPI EQC.budgetGraphAPI

theorem radiumAPI (R : Roster) [ChernAPI R.k] [Good (pt R.k)] [ReelBase R] :
    Shape.Center.RadiumAPI R := by
  have : Kite.Dawn R := Kite.daybreak R
  have : Shape.Center.FlareAPI R := Shape.Center.ignite R
  exact Shape.Center.moonrise R FluorLaw.glimmer
    (Shape.Center.buoying Shape.arborLaw)

attribute [scoped instance] radiumAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
