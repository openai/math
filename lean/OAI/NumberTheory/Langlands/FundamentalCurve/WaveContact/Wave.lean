module

public import OAI.NumberTheory.Langlands.ContactAverage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.TimeGroup.Lambda

/-! Sum-of-contacts law. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Wave K]

/-- The weighted Lévy measure is the sum of average contacts. P2, §20.3.8. -/
class WaveContact : Prop where
  lambda_eq_sum : TimeGroup.lambda (Wave.omega K) = Measure.sum (contactAt K)

end OAI.NumberTheory.Langlands.FundamentalCurve
