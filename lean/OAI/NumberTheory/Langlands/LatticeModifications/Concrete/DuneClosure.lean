module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Dune
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Sirocco
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.LowClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.OrbitClosure

/-!
Full branch cover.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG AG.Space Wall

variable {R : Roster} (S : Shape R)

theorem duneLaw : S.DuneLaw := by
  exact S.duneLaw

attribute [scoped instance] duneLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
