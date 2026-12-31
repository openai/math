module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shelf
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ConcertClosure

/-! # Stocked closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall Filter
open scoped AG.Concrete Concrete

public theorem stocked : ∀ᶠ r in Reservoir.wellspring.full, r.Stocked := by
  exact concert.mono fun _ h => Reservoir.Resounding.stocked h.1

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
