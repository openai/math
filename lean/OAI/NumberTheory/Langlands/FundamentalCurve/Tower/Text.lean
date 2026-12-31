module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StandardWritten
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.WrittenProof
import OAI.NumberTheory.Langlands.FundamentalCurve.AxisBridge
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWireTransition.Transition
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SetupAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI.Motion
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure

/-!
# Reading standard families
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric]

theorem familyReading_spine : T.FamilyReading := by
  have : Arith.HaveTiltTrick := Arith.HaveTiltTrick.proved
  have := spot_proved B.R
  have := Arith.SlopeKit.proved B.R
  have := HaveWireTransition.proved
  have := SingleLevelActionAPI.proved
  have := Jet.MotionAPI.proved
  have := Jet.SetupAPI.proved
  have := Arith.SpCylAPI.proved
  have := Arith.ResolutionAPI.proved_false
  apply T.familyReading
  apply graphPitch
  intro p a b A X h
  have : Arith.HaveCanSpec := Arith.HaveCanSpec.proved
  have : (B.P.spec p).Good := Arith.HaveCanSpec.good (B.prime p)
  exact (B.P.spec p).sp_eq_spRat a b h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
