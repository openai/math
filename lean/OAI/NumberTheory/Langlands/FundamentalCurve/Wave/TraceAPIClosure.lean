module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure

/-! Trace API closure via P1. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

public theorem traceAPI : TraceAPI := by
  exact @traceAPI_of_waveTheory _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.waveTheory

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
