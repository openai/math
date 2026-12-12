module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Package
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Independent
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Geometric
public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExpressionDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.E.EtGeo

/-! # Assembly interfaces for the exact adelic image theorem -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Effective

/-- Inputs about a geometric class for the deduction of the J theorem. -/
structure PackageInput (geo : GeoPred) (seed : SysData) : Prop where
  algorithm : GeoAlgorithm geo seed
  byPeriod : GeoByPeriod geo seed
  closed : GeoClosed geo
  comparison : AllSys geo (fun _ _ _ _ _ X => X.ComparisonResults)
  frobenius : ∃ φ, FrobeniusClassesAll geo φ
  deRham : AllSys geo (fun _ _ _ _ _ X => X.IsDeRham)
  etOrbit : E.EtOrbit geo
  eAlgorithm : E.EFromPeriod geo
  geometric : GeometricInput geo

def PackageTheorem : Prop :=
  ∀ geo seed, PackageInput geo seed → Package geo seed

def ResidualTheorem : Prop :=
  ∀ geo seed, PackageInput geo seed → ResidualAll geo

end OAI.NumberTheory.Transcendence.MumfordTate.J
