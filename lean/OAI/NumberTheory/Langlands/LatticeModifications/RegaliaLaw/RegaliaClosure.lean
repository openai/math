module

public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceRegalia
public import OAI.NumberTheory.Langlands.Law.Join

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.RegaliaProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ScreenLaw.ScreenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.RankCoinClosure
import OAI.CategoryTheory.Langlands.ZoomProof
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Spring.Spring
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure

import OAI.NumberTheory.Langlands.LatticeModifications.RideLaw.RideProof

/-! # Activation of RegaliaLaw -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

public theorem RegaliaLaw.proved {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [TensorMeasured N] [AllLengths N]
    (join : Law.JoinPrinciple N) : RegaliaLaw N := by
  have := Spring.canvas
  have := Spring.cast
  have := DG.Db.law
  have := Calibration.PanelLitAPI.proved join
  have := Calibration.local_closed join
  have := ScreenLaw.proved
  have := RankCoinLaw.proved
  have := PIT.Rollout.tools
  have := zoomKit
  have := Stock.stepLaw
  have := RideLaw.proved
  exact PIT.Folio.regaliaLaw

end OAI.NumberTheory.Langlands.LatticeModifications
