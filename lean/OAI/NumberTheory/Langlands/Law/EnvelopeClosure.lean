module

public import OAI.NumberTheory.Langlands.LawEnvelope
public import OAI.NumberTheory.Langlands.Law.Main

import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeProof
import OAI.NumberTheory.Langlands.Law.CoupleProof
import OAI.Logic.Langlands.Deliver

/-! Closure of law envelopes and the coupling lemma. -/

namespace OAI.NumberTheory.Langlands.Law

public instance envelopeAPI : EnvelopeAPI := by
  exact haveEnvelopeAPI

public instance coupleAPI : CoupleAPI := by
  exact proveCouple

end OAI.NumberTheory.Langlands.Law
