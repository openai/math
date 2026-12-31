module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Topology
public import OAI.NumberTheory.Langlands.Plaques.PlaqueDefs

/-!
# Labels of a marked wall
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open MulOpposite

/-- Rational change group, one slot. -/
abbrev Ground.J (G : Ground) := _root_.OAI.NumberTheory.Langlands.LatticeModifications.J G.p G.k G.n G.σ

/-- Rational change group, many slots. -/
abbrev Roster.JAll (R : Roster) := R.I → R.J

/-- Label setting. The labels and plaque algebra are joint; thus in
products we can restrict to plaques with respect to only some slots
or consider correlated labels. -/
structure Setting (R : Roster) where
  D : Type
  [action : MulAction R.JAllᵐᵒᵖ D]
  plaques : Plaques R.JAll D

attribute [instance] Setting.action

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
