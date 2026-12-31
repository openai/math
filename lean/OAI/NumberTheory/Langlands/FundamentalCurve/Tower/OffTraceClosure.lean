module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OffLaw.OffTraceLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.EnoughLocal
import OAI.NumberTheory.Langlands.FundamentalCurve.NuClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.OffTraceField
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceAPIClosure

/-!
# Trace law for `T.harmonic`

Using APIs for the parameter and height spectrum.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED

variable [EnoughLocal] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem offLaw (V : HilbRep (TimeGroup T.K)) [Wave.Realizes V] :
    OffLaw V := by
  have := nuLaw T
  have := Wave.traceAPI
  exact offLaw_of V

/-- fc:rec:trace formula on harmonic representation, including trace class,
separation of averages and readout. -/
theorem harmonic_offLaw [Division] [HaveHeightSpectrum] [B.R.NeutralTensor] :
    OffLaw T.harmonic.toHilbRep :=
  T.offLaw T.heightRep

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
