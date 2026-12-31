module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.StageProof
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalSlopeAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SetupPricesAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesAPI
import OAI.NumberTheory.Langlands.ED.VH.ClosureVH
import OAI.NumberTheory.Langlands.ED.SkewAPI
import OAI.NumberTheory.Langlands.ED.AnomalyProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure

/-! # Renewal closure: StageAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections

open ED

theorem StageAPI.proof [Division] [Division.Laws] [PencilExtension.{0}] : StageAPI := by
  let := anomalyAPI
  let := EvalSlopeAPI.proof
  let := SetupPricesAPI.proof
  let := RatesAPI.proof
  let := VH.proof
  let := SkewAPI.proof
  let := Arith.DeviationAPI.proof
  exact StageAPI.of_bill

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
