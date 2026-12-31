module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.KeeperAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Ready
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Listen
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopeTensor.EvalProfileTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureGerm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI.ClosureCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.VisibilityAPI.Visibility
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Phase
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI.LargeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.API.ExtensionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.API.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.API.Closure

/-!
# Joint assembly of Q realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith

attribute [local instance]
  GermAPI.proved CoreAPI.proved SpCylAPI.proved
  Jet.VisibilityAPI.proved Jet.MotionAPI.proved
  Horizon.API.proved JetLaw.API.proved
  PNT.primeTheorem LargeBatteryAPI.proved Valise.API.proved
  HaveTiltTrick.proved

theorem actuate : RealizeAPI ∧ KeeperAPI := by
  apply ready Jet.PhaseTheorem.proved
  intro B _ _
  exact ⟨inferInstance, SlopeTensor.proved _, inferInstance, listenAll⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
