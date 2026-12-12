module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XDegreeOne
import OAI.NumberTheory.Transcendence.Geo.Betti.Torus

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

theorem AVDegreeOneTheory.assemblyStep : AVDegreeOneTheory where
  torus _ _ _ := Betti.DegreeOneGenerated.torus

end OAI.NumberTheory.Transcendence.AGp
