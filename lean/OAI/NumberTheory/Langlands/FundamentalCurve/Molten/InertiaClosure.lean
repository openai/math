module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Inertia
public import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Focus
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Spark
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ArtinAPI
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Dual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Spindle
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections

public theorem inertia (B : Base) [B.Valid] (F : GField) (p : Nat.Primes) (e : B.P.Eval p) :
    Inertia B F p e := by
  have := Arith.haveGroupingKit
  have := Arith.HaveCanSpec.proved
  have := Arith.EvalRank.proved
  have := Arith.HaveTiltTrick.proved
  have := Tape.Label.artinAPI
  have := Base.haveDual
  have := Mixed.Finish.dualSpindleAPI
  have := Mixed.Finish.haveSpindle
  have := Jet.SetupAPI.proved
  have := Jet.MotionAPI.proved
  have := KernelAPI.proved.toCoreAPI
  have := Arith.SpCylAPI.proved
  exact ignite proved focus

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten

