module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorOutput
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrDefs
public import OAI.NumberTheory.Transcendence.Deep.Frob.Compat

/-! # Crystalline detection for geometric systems: statement -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open Deep Groups

def Detection : Prop :=
  ∀ pp : PP, pp.Basic → pp.Crystalline → DetectorOutput (sysRule pp ⊥) pPhi

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
