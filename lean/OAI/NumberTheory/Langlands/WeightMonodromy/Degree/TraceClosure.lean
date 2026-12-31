module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.TraceStatement
import OAI.NumberTheory.Langlands.WeightMonodromy.TraceClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-!
# Degree bound wrapper
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

theorem jordanFieldBound : JordanFieldBound := by
  exact @of_trace traceTheorem PNT.frobeniusDensity
