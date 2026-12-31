module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Catalyst
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.FairProof
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.PageProof
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.CatalystProof

/-!
Closure: price through arbitrary vacua.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

theorem fairLaw [Bursary.LoanBank] : FairLaw := by
  exact fairProof

theorem pageLaw : PageLaw := by
  exact pageProof

theorem catalystLaw : CatalystLaw := by
  exact catalystProof

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
