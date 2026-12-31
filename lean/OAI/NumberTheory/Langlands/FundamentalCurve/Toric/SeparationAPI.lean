module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Instrument
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SeedAPI.Seed

/-!
# Short-cut separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC

def HaveSeparation : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.Coherent] [B.R.NeutralTensor] {s}
    (r : Realization s B), Separation (axes r)

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
