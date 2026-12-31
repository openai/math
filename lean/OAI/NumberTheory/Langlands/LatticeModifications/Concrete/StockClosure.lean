module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StockAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberRise
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure

/-!
# Stock and key: concrete activations
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall

attribute [local instance] AG.wrapAPI activatePostmarkAPI

theorem amberKeyAPI (R : Roster) : AmberKeyAPI R := by
  refine ⟨fun A b => ?_⟩
  let : ScanAPI R := @Lamp.HomeAPI.scan R inferInstance inferInstance inferInstance
  exact b.keyed

theorem amberStockAPI (R : Roster) [R.Valid] [ReelBase R] :
    AmberStockAPI R := by
  constructor
  intro S c _ _ L sensors A b p
  let := c.unique
  let : ScanAPI R := @Lamp.HomeAPI.scan R inferInstance inferInstance inferInstance
  exact L.stocked sensors b p

attribute [scoped instance] amberKeyAPI amberStockAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
