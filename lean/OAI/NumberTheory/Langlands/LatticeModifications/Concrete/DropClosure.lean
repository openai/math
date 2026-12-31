module

public import OAI.NumberTheory.Langlands.LatticeModifications.DropAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Witness.WitnessClosure
import OAI.NumberTheory.Langlands.AG.GrassProperties
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Roots.House

/-!
# Lattice contraction descent closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    [AG.ZeroCast k p] [PerfectRing k p]

@[scoped instance 100]
theorem dropAPI : DropAPI p k := by
  have : Drop.Roots.RootProjective k := by
    constructor
    intro X ι _
    exact (AG.Grass.Build.proper (by intro A x; rw [AG.QC.free_obj]; infer_instance) 1).universallyClosed
  exact Drop.Roots.dropAPI

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
