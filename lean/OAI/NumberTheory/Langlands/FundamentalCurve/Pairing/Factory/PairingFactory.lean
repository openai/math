module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StableKit.StableKit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Workshop

/-! # Pairing workshop supply -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Forms

variable {B : Base} [B.R.NeutralTensor] [Points B.k]

class Factory (T : Tower B) [SecondCountableTopology T.K] : Prop where
  make {L : T.Level} [L.CompactLaws] {H : Harmonic L.ground.K}
    {m : Metering (L.kit H)} : L.StableKit m → Workshop m

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
