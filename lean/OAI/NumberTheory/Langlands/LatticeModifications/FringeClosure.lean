module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic

import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Truck
import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.DropClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG

attribute [local instance]
  Concrete.dropAPI ampleAPI chartedAPI Grass.api properDescent

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  [IsAlgClosed k]

theorem fringeLaw (n : ℕ) : FringeLaw p k n := by
  exact Fringe.law p k n

theorem relPicAPI : RelPicAPI p k := by
  have := ZeroCast.charP k p
  exact Fringe.gala p k

namespace Concrete

attribute [scoped instance] fringeLaw relPicAPI

end Concrete

end OAI.NumberTheory.Langlands.LatticeModifications
