module

public import OAI.NumberTheory.Langlands.LatticeModifications.Counts
import OAI.NumberTheory.Langlands.LatticeModifications.TillProof
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateClosure
import OAI.NumberTheory.Langlands.Price.InitialProof

/-!
# Till law and additional counts — closure
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

attribute [local instance]
  Price.initialAPI_closed
  Collapse.rateTheorem Collapse.trivialTheorem

theorem tillLaw : TillLaw := by
  exact proveTillLaw

theorem countsLaw : CountsLaw := by
  exact proveCountsLaw

end OAI.NumberTheory.Langlands.LatticeModifications
