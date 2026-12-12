module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Elementary (aka prime, or irreducible) finite correspondences

Definition by a generic point of the product with finiteness and dominance
onto an irreducible component. In particular for smooth schemes this means
onto a connected component.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Transfers

variable {k : Type} [Field k] {S X Y : SchFT k}

open TopologicalSpace Scheme.IdealSheafData

/-- Reduced closure of a point. -/
def locus (X : SchFT k) (x : X.X) : SchFT k :=
  X.closedSub (vanishingIdeal (Closeds.closure {x}))

/-- Inclusion of the closure. -/
def locusι (X : SchFT k) (x : X.X) : locus X x ⟶ X :=
  X.closedImm _

/-- Elementary finite correspondence from `S` to `X`. -/
@[ext]
structure Elementary (S X : SchFT k) where
  η : (S.prod X).X
  generic : (SFT.fst S X).hom η ∈ genericPoints S.X
  finite : IsFinite (locusι (S.prod X) η ≫ SFT.fst S X).hom

namespace Elementary

variable (E : Elementary S X)

/-- The closed subscheme. -/
abbrev V : SchFT k := locus (S.prod X) E.η

/-- The closed immersion. -/
abbrev ι : E.V ⟶ S.prod X := locusι (S.prod X) E.η

/-- Finite leg of the span. -/
def proj : E.V ⟶ S := E.ι ≫ SFT.fst S X

/-- The leg to X. -/
def arrow : E.V ⟶ X := E.ι ≫ SFT.snd S X

end Elementary

end OAI.NumberTheory.Transcendence.MixedTate.Transfers
