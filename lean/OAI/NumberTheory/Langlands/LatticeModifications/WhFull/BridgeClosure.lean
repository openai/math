module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Parley
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.ConcordClose
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.CloseDesk
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.CloseGoldwork
import OAI.NumberTheory.Langlands.LatticeModifications.CloseEval
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.CloseYield
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.LooseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Calculus.CameraClosure

/-! # Parley -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

public theorem parleyLaw : ParleyLaw := by
  have := FullTest.goldworkLaw
  have := FullTest.paintLawL
  have := deskLaw
  constructor
  intro _ _ _ _ _ P _ _ _ h
  exact parley_of P h (DeskLaw.desk P h).strict (P.concord h) (P.united h) (P.glider h)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
