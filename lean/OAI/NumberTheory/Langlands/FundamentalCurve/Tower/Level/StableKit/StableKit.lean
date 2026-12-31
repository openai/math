module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Recovery
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Clean

/-! # Unary physical input to pairing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level)

open Forms

variable [Points B.k] {H : Harmonic L.ground.K} (m : Metering (L.kit H))

/-- Metering validity and stability facts for workshop. -/
structure StableKit : Prop where
  valid : m.Valid
  stable : ∃ i, m.ModelsStable i
  settled : (m.marking ((L.kit H).ord 1)).Settled
  perp (f : B.model.R →ₐ[B.k] B.model.R) {σ} : L.frame.Clean σ f →
    ∀ x, L.score.rat x → m.perp (f x) = m.perp x

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
