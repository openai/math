module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NFormsEff
public import OAI.NumberTheory.Transcendence.Eff.Cochain

/-! # Assembly of effective global forms operations -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

attribute [local effect] NForms.can_ops NForms.can_smul NForms.can_map

theorem EDRForms.assemblyStep [RegAPI] [FullMapAPI] [SubAPI] [FreeAbAPI]
    (h : FormsSemi) : EDRForms where
  ops := by eff
  map := by eff
  aff := NForms.can_aff h
  cellOps := by eff
  pull := by eff

end OAI.NumberTheory.Transcendence.Effective
