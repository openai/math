module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet.Registry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactSamples
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Valid

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

/-- Exact Gaussian pitch samples on some scalar tape. -/
def ExactTheorem [PeriodRings] : Prop :=
  ∀ (P : Packet), P.Valid → P.Registry →
    ∃ (B : Base) (_ : B.Valid) (_ : B.R.Coherent) (_ : B.R.Complete), HasSamples B.P P.sig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
