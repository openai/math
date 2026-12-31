module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalRunnerMorphAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorphProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.InterpolationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI.EvalMPClosure

/-! # Renewal closure: RunnerMorphAPI -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

theorem RunnerMorphAPI.proof : RunnerMorphAPI := by
  let := TapeMap.PhaseAPI.proved
  let := Arith.HaveTiltTrick.proved
  let := Arith.HaveCanSpec.proved
  let := Arith.EvalMPAPI.proved
  exact RunnerMorphAPI.of_transport

end OAI.NumberTheory.Langlands.FundamentalCurve
