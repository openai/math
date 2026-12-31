module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsSlotsAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI.Optimizers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Slot

/-! Closure module for `SlotsAPI`. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

public theorem SlotsAPI.proved : SlotsAPI := by
  exact @slotsAPI KernelAPI.proved OptimizationAPI.proved Resolutions.proved
    RegularResolutionAPI.proved BasedLifts.proved Jet.SlotAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve
