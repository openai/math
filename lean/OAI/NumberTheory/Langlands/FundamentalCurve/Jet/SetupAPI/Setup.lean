module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeSource.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer

/-!
# Setup (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

public theorem SetupAPI.proved : SetupAPI := by
  exact @setup_of_transfer HaveTapeSource.proved HaveTapeTransfer.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
