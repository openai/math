module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactSamples
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.HasOutput.Output
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Valid

/-!
# From calibrated samples to exact compact markers

Combined output API of `Trials` and `Sector`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

def SlotResult : Prop :=
  ∀ {B : Base} [B.Valid] [B.R.Coherent] [B.R.Complete] {s : Signal},
    s.Valid → s.FiniteSpectrum → HasSamples B.P s →
    ∃ B' : Base, B'.Valid ∧ HasOutput B'.P s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
