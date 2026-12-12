module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueDefs
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys

/-! # Intrinsic characterization: assembly node for geometric systems -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Deep

def IntrinsicSupply : Prop :=
  ∀ (pp : PP) [pp.Model], IntrinsicAll (Geometric pp)

end OAI.NumberTheory.Transcendence.MumfordTate.J
