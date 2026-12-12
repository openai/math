module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

def LineTheorem.{u} : Prop :=
  LineVariation.{u} (fun Y n => (Cell.single Y).F (.id ℂ) n)

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
