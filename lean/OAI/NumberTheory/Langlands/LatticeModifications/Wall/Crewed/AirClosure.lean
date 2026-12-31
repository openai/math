module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Parade
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.GaleProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ModelClosure
import OAI.NumberTheory.Langlands.AG.Concrete.HeightBaseClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete Concrete
attribute [local instance] landAPI

variable {R : Roster}

theorem airAPI (S : Shape R) : AirAPI S := by
  exact proveAirAPI

attribute [local instance] airAPI

theorem swayAPI (S : Shape R) : SwayAPI S := by
  exact proveSwayAPI

theorem recastAPI (S : Shape R) : RecastAPI S := by
  exact proveRecastAPI (fun _ o => o.theater) (fun _ o _ _ x => nice_of_noble x o)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.airAPI Wall.Crewed.swayAPI Wall.Crewed.recastAPI
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
