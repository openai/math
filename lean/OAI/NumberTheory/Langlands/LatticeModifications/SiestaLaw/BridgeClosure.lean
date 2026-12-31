module

public import OAI.NumberTheory.Langlands.LatticeModifications.SiestaLaw.BridgeLaw
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.CloseSwitch
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Ampacity

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem SiestaLaw.proved : SiestaLaw := by
  have := PIT.bareHand
  have := PIT.openWater
  have := PIT.bareHandLaw
  have := PIT.Upper.close
  have := PIT.Forge.DialLaw.proved
  have := haveCanvasLaw
  have := PIT.gridLaw
  have := PIT.Forge.wheelLaw
  have := haveSwitchgear
  have := haveCastLaw
  have := Test.rfLaw
  have := havePackLaw
  have := clearFilmLaw
  have := Lab.BookLaw.proved
  refine siestaLaw ?_
  intro _ _ _ _ _ _ _ _ _ _ _ _ g c
  exact Emission.Years.green_bridge g.sheen.1.toProduction g.scenery g.dock g.floor c

end OAI.NumberTheory.Langlands.LatticeModifications
