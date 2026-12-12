module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-! # Determinant line -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

/-- A line bundle representing the top exterior power, for a vector bundle
of constant rank. (Arbitrary if the hypothesis isn't met.) -/
def detLine (M : ModSh X.𝒪) : X.Line :=
  Classical.epsilon fun L => ∀ n, M.VBOfRank n →
    Nonempty ((M.exterior n).Equiv L.toMod)

end OAI.NumberTheory.Transcendence.ModSh
