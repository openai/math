module

public import OAI.NumberTheory.Langlands.LMS.HaveScreen.ScreenAPI
import OAI.NumberTheory.Langlands.LMS.ScreenProof.Oven
import OAI.NumberTheory.Langlands.LMS.MaxClosure
import OAI.NumberTheory.Langlands.LMS.HeightClosure
import OAI.NumberTheory.Langlands.LMS.Stage.RulerClosure
import OAI.NumberTheory.Langlands.LMS.SyncClosure
import OAI.NumberTheory.Langlands.LMS.Rel
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.LMS.TitsClosure
import OAI.NumberTheory.Langlands.LMS.ResizeExists
import OAI.NumberTheory.Langlands.LMS.LimitExists
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Rack.LimitProof

/-! # Discharge HaveScreen -/

namespace OAI.NumberTheory.Langlands.LMS

public theorem haveScreen : HaveScreen := by
  let _ := haveMax.{0,0}
  let _ := haveHeight.{0,0}
  let _ := Stage.haveRuler.{0,0}
  let _ := jTheory.{0}
  let _ := titsTheory.{0}
  let _ := relTheory.{0}
  let _ := haveSync.{0}
  let _ := resizeTheory.{0}
  let _ := limitTheory.{0}
  let _ := Rack.limitAPI
  let _ := ScreenProof.haveSpan
  let _ := ScreenProof.syncHull
  exact ScreenProof.inputs.screen

end OAI.NumberTheory.Langlands.LMS
