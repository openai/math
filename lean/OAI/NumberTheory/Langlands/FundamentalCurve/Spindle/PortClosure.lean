module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PortProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-!
# Closure via resolution closures
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open ArithmeticIntersections.Arith

theorem portAPI : PortAPI := by
  let := BasedLifts.proved
  exact @portAPI_core ResolutionAPI.proved_false RegularResolutionAPI.proved
      BasedTestAPI.proved inferInstance BasedUniqueAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
