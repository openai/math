module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mission
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-!
# Outpost vocalist

Just expose the package underlying the mission vox.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Outpost

variable [GenericKit.{0}] {B : Backdrop}

noncomputable abbrev singer (o : Outpost B) : Vocalist B.rates o.p o.C where
  tuner := o.tuner
  geo := o.geo
  choir := o.choir
  rep := o.rep
  vocal := o.vocal

