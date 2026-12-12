module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge

/-! # Semidecision for the Hodge filtration -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

class EDRHodge : Prop where
  fil : Can (ECELL ℚ X, INPUT (i p : ℤ) (x : X.HD i),
    semi (x ∈ X.FD i p))

attribute [effect] EDRHodge.fil

end OAI.NumberTheory.Transcendence.Effective
