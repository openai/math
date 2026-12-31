module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tag
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.HarnessClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FringeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MintClosure

/-! # Shop closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open Wall

theorem shopAPI (R : Roster) : Shape.ShopAPI R := by
  have := panelBillAPI R
  exact Shape.shopAPI R (Shape.mintAPI R)

attribute [scoped instance] shopAPI

theorem tagAPI (R : Roster) : TagAPI R := by
  exact Wall.tagAPI R

attribute [scoped instance] tagAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
