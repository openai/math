module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI.Specialization
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.VisibilityAPI.Visibility

/-!
# Closure: phase and cover theorems
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

theorem PhaseTheorem.proved : PhaseTheorem := by
  exact @phase SetupAPI.proved KernelAPI.proved MotionAPI.proved SpecializationAPI.proved

theorem CoverTheorem.proved : CoverTheorem := by
  exact @cover SetupAPI.proved KernelAPI.proved MotionAPI.proved SpecializationAPI.proved
    VisibilityAPI.proved HaveTiltTrick.proved TangentAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
