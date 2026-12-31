module

public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler
import OAI.NumberTheory.Langlands.LMS.Stage.RulerProof
import OAI.NumberTheory.Langlands.LMS.HeightClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.LMS.ResizeExists

/-! # Discharge HaveRuler -/

namespace OAI.NumberTheory.Langlands.LMS.Stage

universe u v

public theorem haveRuler : HaveRuler.{u, v} := by
  let _ := resizeTheory.{u}
  let _ := jTheory.{u}
  let _ := haveHeight.{u,v}
  exact ruler_of_resize

end OAI.NumberTheory.Langlands.LMS.Stage
