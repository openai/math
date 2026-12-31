module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.API
import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Award
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.CategoryTheory.Langlands.ZoomProof
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelClosure
import OAI.NumberTheory.Langlands.Calibration.LocalClosure
import OAI.NumberTheory.Langlands.DG.IntegerStepComplete
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! # Activation -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight

open CategoryTheory.Langlands
open DG

public theorem API.proved : API := by
  have := BUP.law_closed
  have := zoomKit
  have := haveCanvasLaw
  have p : Panels := fun j =>
    ⟨Calibration.PanelLitAPI.proved j,Calibration.local_closed j⟩
  refine { port := Law.portCriterion
           stepLaw := Stock.stepLaw
           offers := fun W _ => award p W
           step := ?_ }
  intro _ _ _ u _ _ _ _ _ _ _ W _ _ R
  exact award p R.stock R.scales (Db.price_step_complete u (fun i => (W i).C)
    (fun _ _ _ _ e => Stock.Sound.split _ e))

end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
