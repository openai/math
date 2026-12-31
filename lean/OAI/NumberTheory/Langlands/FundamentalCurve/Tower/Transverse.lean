module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelFee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LiftFee
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PayTransverse
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing.MeterClosureBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterClosureRun
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveManyScalars.Field

/-!
# Closure: transverse fees
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections.Arith
variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
variable [T.Valid]

public theorem feeLift_proved : T.FeeLift := by
  let := HaveCompact.proved
  let := TotalOnKit.proved B.R
  let := SlopeKit.proved B.R
  let := BasedLifts.proved
  let := BasedUniqueAPI.proved
  let := ResolutionAPI.proved_false
  let := TowerAPI.proved
  refine T.feeLift fun L z X => ?_
  exact L.scales.translate_deg (L.D.sub.horiz_valid false (by simp)) z X

public theorem feeLaw_proved [SecondCountableTopology T.K] : T.FeeLaw := by
  let := T.feeLift_proved
  let := HavePricing.proved
  let := HaveLevelScores.proved
  let := HaveSupply.proved
  let := HaveManyScalars.proved
  have : ∀ L : T.Level, L.Running := fun L => L.running_proved
  exact feeLaw

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
