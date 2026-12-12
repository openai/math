module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffScheme
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellDefs
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-! # Representation of Betti classes of cells of schemes

Using `esa` on complex points.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Effective

open AlgebraicGeometry

noncomputable section

variable {R : Type} [CommRing R] [ERep R] (s : (Sp R).pt ℂ)

instance (A : SchFT R) [AGFrame A] : SACode ((SFT.anFunctor s).obj A) :=
  (inferInstance : SACode (A.pt s))

example (A : Cell (SchFT R)) [CellRep A] (B : Type) [AddCommGroup B] [ERep B] (i : ℤ) :
    ERep (A.HB s B i) :=
  inferInstance

end
end OAI.NumberTheory.Transcendence.Effective
