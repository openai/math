module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Rep
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.Eff.QuotDefs

/-! # Morphism data when not specifying a map on bases -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

variable {R S : Type} [CommRing R] [CommRing S] [ERep R] [ERep S]

/-- Data for a morphism whose source and target are framed over
possibly different bases: a formula for the graph on names, and
an algorithm for the pullback on sections from the target base. -/
def fullMapData (X : SchFT R) [AGFrame X] (Y : SchFT S) [AGFrame Y]
    (f : X.X ⟶ Y.X) : ETask :=
  mapData X Y f ∧ₑ getE (Sp.adj (f ≫ Y.π))

/-- Data for a point, including the point it lies over. -/
def pointData (X : SchFT R) [AGFrame X] (x : X.X.pt S) : ETask :=
  ptData X x ∧ₑ getE (X.π.pt x).hom

end OAI.NumberTheory.Transcendence.Effective
