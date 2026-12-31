module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Theorem
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Proof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.GateProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Phase

/-!
# Stability theorem
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections

public theorem StableTheorem.proved : StableTheorem := by
  exact @stable SetupAPI.proved KernelAPI.proved TiltAPI.proved HaveTapeDepth.proved
    PhaseTheorem.proved gateProof

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
