module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GeoSpec
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPModel
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys

/-!
# Geometric inputs to J lifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open Deep

def SupplyAC : Prop :=
  ∀ (pp : PP) [pp.Model]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    Geometric pp K X → ACGood X

def SupplyUniform : Prop :=
  ∀ (pp : PP) [pp.Model]
    {K : IntermediateField ℚ ℂ} [NumberField K]
    {n : Type} [DecidableEq n] [Fintype n] (X : Sys K n),
    Geometric pp K X → UniformUnipotent X

def SupplyGeo : Prop :=
  ∀ (pp : PP) [pp.Model], GeometricInput (Geometric pp)

theorem SupplyGeo.assemblyStep : SupplyAC → SupplyUniform → SupplyGeo := by
  intro a u pp _ K _ n _ _ X h
  exact ⟨a pp X h, u pp X h⟩


end OAI.NumberTheory.Transcendence.MumfordTate.JLift
