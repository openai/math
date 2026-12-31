module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Bath
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ShelfClosure

/-! # The unary ordinary bath closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall
open scoped AG.Concrete Concrete

theorem fountain :
    ∀ᶠ r in Reservoir.wellspring.full, ∀ c, FlowsInto r c → c.Fountain := by
  have := haveLocale
  filter_upwards [stocked] with _ hr
  intro c flow
  exact Census.fountain_of_stocked hr (fun h => flow.accept h)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
