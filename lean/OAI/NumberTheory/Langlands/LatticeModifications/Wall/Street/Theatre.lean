module

public import Mathlib.RingTheory.WittVector.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.BSSpace

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

abbrev theatre (c : S.Center) := c.profile.castSpace c.a (WittVector R.p R.k)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
