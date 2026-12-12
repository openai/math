module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader

/-! # Gauges from the Hodge torus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups

variable {k : Type} [Field k] (s : k →+* ℂ)

/-- Gauge given by the Hodge torus action. -/
def hodgeGauge (x : HT) : Gauge s :=
  (FrameOp.hod x).gauge s

lemma archRule_reader_hod (K) (x : HT) :
    (archRule K).reader s (.inl x) = hodgeGauge s x :=
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate
