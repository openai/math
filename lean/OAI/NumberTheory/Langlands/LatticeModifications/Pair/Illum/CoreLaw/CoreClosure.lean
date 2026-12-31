module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RailProof
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pale
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Revue
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.Calibration.LocalClosure
import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.GridAPI.PlateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.RankCoinClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ScreenLaw.ScreenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseKey
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.CategoryTheory.Langlands.ZoomProof
import OAI.NumberTheory.Langlands.Price.InitialProof
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open CategoryTheory.Langlands

open PIT

attribute [local instance]
  Forge.DialLaw.proved Forge.wheelLaw DG.roofLaw gridLaw
  illumination openWater harborCore bareHand
  DayLaw.proved GridAPI.proved RankCoinLaw.proved ScreenLaw.proved
  haveCanvasLaw haveCastLaw zoomKit Stock.stepLaw Price.initialAPI_closed

public theorem CoreLaw.proved : CoreLaw := by
  have := XP.haveService
  have : InvitationLaw := {
    valid j := ⟨Calibration.PanelLitAPI.proved j,Calibration.local_closed j⟩
  }
  have := railLaw
  have := Pale.proved
  have := projectorLaw
  exact coreLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
