module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Field
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

/-- Comparison input over number fields. -/
class NFBase : Prop where
  compared {K : Type} [Field K] [NumberField K] (s : K →+* ℂ) : AllCompared s

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
