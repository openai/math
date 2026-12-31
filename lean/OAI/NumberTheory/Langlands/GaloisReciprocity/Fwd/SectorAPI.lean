module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Calibration
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.HasOutput.Output
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Valid

/-!
# Sector extraction statement

Upstream calibration produces a Gaussian slot meter input on a tower
of scalar tapes, all positive integral widths, with exact pair moments.
Here we pass to a sector: output slot meters now on a compact
finite-dimensional marker space realizing signal by inner product,
with independent-marker law the horizon signal law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

def SectorResult : Prop :=
  ∀ {B : Base} [B.Valid] {s : Signal}, s.Valid → s.FiniteSpectrum → HasInput B.P s →
    ∃ B' : Base, B'.Valid ∧ HasOutput B'.P s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
