module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Seafan
import OAI.NumberTheory.Langlands.FundamentalCurve.Anchor
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCurve.CurveClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompression.Compression
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure

/-! Rove. Closure. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

open Tower.Level

public theorem stranded {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] :
    (∀ L : T.Level, L.Stranded) ∧ (full (T := T)).Contrast := by
  exact @misfit_of HaveCurve.proved HaveExtraScores.proved HaveSupply.proved
    HaveUnaryGates.proved HaveCompression.proved Arith.ResolutionAPI.proved_false
    B _ _ T _ _

end OAI.NumberTheory.Langlands.FundamentalCurve
