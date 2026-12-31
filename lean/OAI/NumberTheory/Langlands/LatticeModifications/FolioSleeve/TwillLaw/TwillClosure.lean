module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.TwillLaw
import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Bind
import OAI.NumberTheory.Langlands.LatticeModifications.Fire.ArcGap
import OAI.NumberTheory.Langlands.LatticeModifications.BareRun
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

/-!
# Closure at TwillLaw

Depends on PIT CloseSea.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

theorem TwillLaw.proved : TwillLaw := by
  exact @TwillLaw.bind Fire.gapKit (@bareRunLaw PIT.bareHand)

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
