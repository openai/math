module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.GaleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.PierProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall AG Space
open scoped AG.Concrete

variable (R : Roster)

@[scoped instance]
public theorem pierAPI : PierAPI R := by
  exact Brooke.pierAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
