module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardAPI
public import OAI.NumberTheory.Langlands.Stabilizers
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stabilize
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.StockClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

/-! Tangential motions from compact-point stabilizers. Closure. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections

open FundamentalCurve

public theorem stabilized {B : Base} [B.Valid] (T : Tower B) [T.Valid] [HaveStabilizers] :
    Stabilized T := by
  let := stock
  let := HaveCompact.proved
  let := HaveSpectrum.proved
  let := EvalGapKit.proved
  let := Arith.TangentAPI.proved
  exact stabilizedCore T

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
