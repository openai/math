module

public import OAI.NumberTheory.Langlands.Endpoint
import OAI.NumberTheory.Langlands.TraceUniform
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Theorem
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.Uniform

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

theorem traceTheorem : TraceTheorem := by
  let := labelTheorem
  let := Trace.uniformFieldTheorem
  exact trace_of_uniform

theorem traceIndependence : TraceIndependence := by
  exact @Trace.independence traceTheorem

end OAI.NumberTheory.Langlands.WeightMonodromy
