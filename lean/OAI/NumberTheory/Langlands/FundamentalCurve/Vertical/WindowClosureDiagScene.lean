module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.WindowDiagScene

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.FundamentalCurve.ClearAPI.ClearAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalPointKit
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.BareGenerates
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SceneConclusion
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual

/-! Closure: diagonal lengths for coherent objects. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
open ArithmeticIntersections

public theorem sceneTheorem {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B)
    [T.Valid] [SecondCountableTopology T.K] : SceneTheorem T := by
  intro _ _ _ _ _ hi S h
  let := HaveDiagActual.proved
  let := IntervalAPI.proved
  let := ClearAPI.proved
  let := Arith.TraceKit.proved
  let := EvalPointKit.proved
  exact h.result hi h.toGood.formGenerates

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
