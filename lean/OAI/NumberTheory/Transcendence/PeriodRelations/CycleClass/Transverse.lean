module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.PrimeCycle

/-!
# K₀ of a transverse pullback

Statement needed in the cycle class construction.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

/-- Transverse intersection in complementary dimensions. -/
class Transverse : Prop where
  pull {k : Type} [Field k] {X Y : SchFT k}
    (hx : IsQuasiProjective X.π) (hy : IsQuasiProjective Y.π)
    {a b : ℕ}
    (hx' : SmoothOfRelativeDimension (b+a) X.π)
    (hy' : SmoothOfRelativeDimension b Y.π)
    (i : Y ⟶ X) (hi : IsClosedImmersion i.hom)
    (Z : X.X.IdealSheafData) (hz : SmoothOfRelativeDimension a (Z.subschemeι ≫ X.π))
    (ht : SmoothOfRelativeDimension 0 ((Z.comap i.hom).subschemeι ≫ Y.π)) :
      K0.pull i.hom (K0.closed Z) = K0.closed (Z.comap i.hom)

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
