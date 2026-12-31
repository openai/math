module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Outside
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure

/-!
# First traces outside the sample: closure
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

theorem outside : Outside := by
  exact @outside_of_recognition recognitionTheorem

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
