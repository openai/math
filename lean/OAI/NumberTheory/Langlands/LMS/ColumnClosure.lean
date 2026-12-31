module

public import OAI.NumberTheory.Langlands.LMS.Builder
import OAI.NumberTheory.Langlands.LMS.ColumnProof
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.LMS.JClosure

/-!
# Stage column theorem closure
-/

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

public theorem columnTheorem : ColumnTheorem := by
  let := recognitionAPI.{0}
  let := jTheory.{0}
  exact columnProof

end OAI.NumberTheory.Langlands.LMS
