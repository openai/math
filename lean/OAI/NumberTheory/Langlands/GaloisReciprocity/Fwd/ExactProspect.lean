module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.ExactAPI

/-! Shared-base measurement, for P8 rational forward. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

/-- Pitch samples for every packet (with registry)
on one arithmetic base. -/
def ExactProspect [PeriodRings] : Prop :=
  ∃ (B : Base) (_ : B.Valid) (_ : B.R.Coherent) (_ : B.R.Complete),
    ∀ (P : Packet), P.Valid → P.Registry → HasSamples B.P P.sig

lemma ExactProspect.exactTheorem [PeriodRings] (h : ExactProspect) :
    ExactTheorem := by
  obtain ⟨B, valid, cohere, full, hall⟩ := h
  exact fun P hp r => ⟨B, valid, cohere, full, hall P hp r⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
