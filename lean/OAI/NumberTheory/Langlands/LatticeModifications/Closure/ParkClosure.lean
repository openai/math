module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Park
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ConcertClosure

/-! # Blooming closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall Filter
open scoped AG.Concrete Concrete

public theorem blooming : ∀ᶠ r in Reservoir.wellspring.full, r.Blooming := by
  exact concert.mono fun _ h => h.2

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
