module

public import OAI.NumberTheory.Langlands.LatticeModifications.Monument
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Bath
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.UniformShelfClosure

/-! # Uniform version of the unary ordinary bath closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall
open scoped AG.Concrete Concrete

theorem geyser :
    ∀ᶠ r in Reservoir.wellspring.full, ∀ c, FlowsInto r c → c.Geyser := by
  have := haveLocale
  filter_upwards [uniform_stocked] with _ hr
  intro c flow
  exact Census.geyser_of_stocked hr (fun h => flow.accept h)

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
