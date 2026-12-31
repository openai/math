module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Piano
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.ConcertClosure

/-! # Resounding closure -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure
open Wall Filter
open scoped AG.Concrete Concrete

public theorem resounding : ∀ᶠ r in Reservoir.wellspring.full, r.Resounding := by
  exact concert.mono fun _ h => h.1

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
