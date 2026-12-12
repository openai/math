module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.CommonDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.GeoDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel

/-! # Qualitative E consequences for actual geometric systems -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Deep

def Supply : Prop :=
  ∀ (pp : PP) [pp.Model], EtOrbit (Geometric pp) ∧
    MotionAll (Geometric pp) ∧ GeometricTheorem (Geometric pp)

end OAI.NumberTheory.Transcendence.MumfordTate.E
