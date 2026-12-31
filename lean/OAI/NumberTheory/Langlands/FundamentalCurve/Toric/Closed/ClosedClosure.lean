module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Closed
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.OC.RankClosure
import OAI.NumberTheory.Langlands.OC.WireClosure
import OAI.NumberTheory.Langlands.OC.WindowProof
import OAI.NumberTheory.Langlands.BoxBoundClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.RawClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Closed.ClosedProof

/-!
# Closed-endpoint dictionary closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Closed

open ArithmeticIntersections
open OC

theorem proved : API := by
  let := Arith.HaveCanSpec.proved
  let := pathAPI
  let := rankAPI
  let := wireAPI
  let := boxBound
  let := rawAPI
  let := proveWinAPI
  exact proof

end Closed

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
