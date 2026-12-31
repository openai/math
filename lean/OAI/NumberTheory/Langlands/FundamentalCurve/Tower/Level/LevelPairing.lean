module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryFC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Coupled
public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.ProductForms
import OAI.NumberTheory.Langlands.FundamentalCurve.Product.Solo.CoupledProof

/-! Read off pairing results at levels. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Forms Pairing Product

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level) [L.CompactLaws] [Points B.k]

/-- The pairing theorem and section identification on X. -/
def XPairing (o : L.ground.Retained) (H : Harmonic L.ground.K) : Prop :=
  ∃ f, Coupled L.ground (H := H) L.xDeck (L.game.xSetup L.score o) L.divDeg f

/-- The descent theorem on the curve. -/
def CPairing (o : L.ground.Retained) (H : Harmonic L.ground.K) : Prop :=
  ∃ f, Coupled L.ground (H := H) L.cDeck (L.game.cSetup true L.score o) L.divDeg f

variable {L} [HaveOmega B.k] {H : Harmonic L.ground.K}
    {m : Metering (L.kit H)} {o : L.ground.Retained}

theorem StackFC.pairing (s : L.StackFC m o) : L.XPairing o H :=
  ⟨s.solo.forms, s.solo.coupled⟩

theorem CurveFC.pairing (s : L.CurveFC m o) : L.CPairing o H :=
  ⟨s.solo.forms, s.solo.coupled⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
