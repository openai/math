module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PlainSurface
import OAI.NumberTheory.Langlands.FundamentalCurve.PlainBuilder
import OAI.NumberTheory.Langlands.FundamentalCurve.SurfaceReduction
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.StudioProof
import OAI.CategoryTheory.Langlands.DensityClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI.PenaltyClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.OpticAPI.OpticClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TestClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RegularResolutionAPI.RegularClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel

/-! # Closure -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Cohom

attribute [local instance]
  ResolutionAPI.proved_false
  BasedLifts.proved
  BasedTestAPI.proved
  RegularResolutionAPI.proved
  HaveTiltTrick.proved
  ActiveTapeAPI.proved
  KernelAPI.proved
  OpticAPI.proved
  PenaltyAPI.proved

theorem PlainSurfaceAPI.proved : PlainSurfaceAPI := by
  constructor
  intro _ _ _ _ _ _ _ A _ _
  obtain ⟨studio⟩ := Film.studio
  exact PlainSurface.exists A

theorem SurfaceAPI.proved : SurfaceAPI := by
  have := PlainSurfaceAPI.proved
  exact SurfaceAPI.reduction

end OAI.NumberTheory.Langlands.FundamentalCurve
