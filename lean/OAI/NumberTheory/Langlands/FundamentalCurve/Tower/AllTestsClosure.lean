module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceAPIClosure

/-!
# Trace of time averages on the common cover

Closure for the trace assertion of §48.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

/-- Theorem 48.2.1: identity and trace class, including the restricted identities
(on all open subgroups, in particular for any number field). -/
theorem allTests {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (V : HilbRep (TimeGroup T.K)) (h : Wave.Realizes V) :
    Wave.AllTests V := by
  let := haveWave
  let := Wave.traceAPI
  infer_instance

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
