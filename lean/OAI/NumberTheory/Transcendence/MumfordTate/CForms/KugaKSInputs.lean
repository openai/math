module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaRestriction

/-! # Assembly interface for Kuga–Sato periods -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

/-- Kuga–Sato packet conclusions for any model satisfying the comparison axioms. -/
def KSInputs : Prop :=
  ∀ pp : Deep.PP, pp.Model →
    KS (Geometric pp) (sysRule pp ⊥) ∧
    (∃ t, Inputs (Geometric pp) t) ∧
    Realizations (Geometric pp) (sysRule pp ⊥)

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
