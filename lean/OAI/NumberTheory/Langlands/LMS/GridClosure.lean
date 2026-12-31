module

public import OAI.NumberTheory.Langlands.LMS.GridAPI

import OAI.NumberTheory.Langlands.LMS.GridProof
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.LMS.HeightClosure

/-! Grid API closure. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

universe u v

theorem haveGrid : HaveGrid.{u,v} := by
  let _ := recognitionAPI.{u}
  let _ := haveHeight.{u,v}
  exact haveGrid_of

end OAI.NumberTheory.Langlands.LMS
