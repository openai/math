module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enforces
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Florid

/-! FC conclusions needed for powers (Paper 3).
Extends Paper 2's endpoint `CurveFC`. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Forms Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) [L.CompactLaws] [Points B.k] {H : Harmonic L.ground.K}
  (m : Metering (L.kit H)) (o : L.ground.Retained)

structure PowerFC : Prop extends L.CurveFC m o where
  divPull : L.ground.DivPull
  florid : m.Florid L.divDeg
  enforces : m.CurveEnforces

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
