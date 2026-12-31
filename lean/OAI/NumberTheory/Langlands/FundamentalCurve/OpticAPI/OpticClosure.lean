module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI.OpticVerify
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Slot

/-!
Koszul observation on a tower.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem OpticAPI.proved : OpticAPI := by
  exact @OpticAPI.verify HaveTiltTrick.proved DeviationAPI.proof FocusSlopeAPI.proved
    PenaltyAPI.proved KernelAPI.proved LevelSourceAPI.proved Jet.SetupAPI.proved Jet.SlotAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
