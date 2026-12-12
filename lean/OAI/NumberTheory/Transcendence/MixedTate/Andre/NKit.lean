module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NCriterion
public import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Polarizing

/-! # Upstream cohomological inputs for motivated cycles -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

class SP.Kit : Prop where
  path (X : SP) : PathConnectedSpace X.pt
  finite (X : SP) : MVFinite X.pt
  ranks : ProjectiveData qc
  positive {X : SP} (e : X.Emb) :
    ∃ h, ∃ g : Op, g.chi = 1 ∧
      Polarizing X.dim (pullH ℚ (e.map.an qc) 2 h) (fun i => g.act X i)

end OAI.NumberTheory.Transcendence.MixedTate.Andre
