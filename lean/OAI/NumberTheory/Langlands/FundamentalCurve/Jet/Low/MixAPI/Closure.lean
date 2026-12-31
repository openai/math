module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Finish
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsAPI.SlotsAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.TiltAPI.Tilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeDepth.Depth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyClosure

/-!
# Mixed slot estimate (closure)
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith

public theorem MixAPI.proved : MixAPI := by
  exact @mix SlotsAPI.proved TiltAPI.proved KernelAPI.proved SetupAPI.proved
    HaveTapeDepth.proved HaveTapeTransfer.proved modesTheory waveTheory tinyTheory

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
