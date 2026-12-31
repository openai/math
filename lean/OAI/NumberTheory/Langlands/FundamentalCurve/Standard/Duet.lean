module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Mirror
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

/-!
# Orientation comparison
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open ArithmeticIntersections Arith ArithmeticShtukas.Hedge

variable {B E : Base} [B.Valid] [E.Valid] {r : Reversal B.R E.R}

theorem ledger_of_dual (h : B.Dual E r) : OpLedger h := by
  have := spot_proved B.R
  have := spot_proved E.R
  have := EvalSimplex.proved
  have := TangentAPI.proved
  have := HaveCanSpec.proved
  exact opLedger h

theorem mirrors_of_bond {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {ξ : Back T E} (b : Bond r T ξ) : Mirrors r ξ := by
  have := b.valid
  have : SecondCountableTopology (turn T ξ).K := ‹SecondCountableTopology T.K›
  have := ResolutionAPI.proved_false
  have := HaveWireTransition.proved
  exact mirrors b

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
