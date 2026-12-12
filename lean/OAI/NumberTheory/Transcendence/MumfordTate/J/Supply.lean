module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.PackageInput
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Seed

/-! # Assembly nodes for use with geometric systems -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Effective Deep

def PackageSupply : Prop :=
  ∀ (pp : PP) [pp.Model], PackageInput (Geometric pp) (geoSeed pp)

end OAI.NumberTheory.Transcendence.MumfordTate.J
