module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matins
import OAI.NumberTheory.Langlands.LatticeModifications.MatinsProof
import OAI.NumberTheory.Langlands.LatticeModifications.Fire.ArcGap
import OAI.NumberTheory.Langlands.LatticeModifications.BareRun
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem MatinsLaw.proved : MatinsLaw := by
  have := PIT.bareHand
  have := Fire.gapKit
  have := bareRunLaw
  exact matinsLaw

end OAI.NumberTheory.Langlands.LatticeModifications
