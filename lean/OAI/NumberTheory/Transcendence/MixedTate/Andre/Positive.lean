module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Op
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Polarizing

/-! Positivity for a single operation. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti

def Positive : Prop :=
  ∃ g : Op, g.chi = 1 ∧ ∀ (X : SP)
    {ι : Type} [Finite ι] (e : X.alg ⟶ PSpace.rel ι _),
    IsClosedImmersion e.hom →
      ∃ x, Polarizing X.dim (pullH ℚ (e.an SP.qc) 2 x) (fun i => g.act X i)

end OAI.NumberTheory.Transcendence.MixedTate.Andre
