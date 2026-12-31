module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.PrincipalizeLaw.Principalize
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.PrincipalizeProof
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.HarvestClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.RakeClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

open scoped AG.Concrete Concrete
attribute [local instance] landAPI

variable {R : Roster}

theorem principalizeLaw (S : Shape R) : PrincipalizeLaw S := by
  exact provePrincipalizeLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
attribute [scoped instance 100]
  Wall.Crewed.principalizeLaw
end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
