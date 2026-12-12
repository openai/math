module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EtFormula
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtOp

/-! # Étale assembly -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

public theorem EtReady.assemblyStep [ArtinKit] [Cell.Frames.Existence] [EmptyNatural]
    (h : MeasureET.EtTransport) : EtReady :=
  etReady h fun S ℓ σ => ⟨etGauge _ ℓ σ, etGauge_gl_rat ℓ σ S.b⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
