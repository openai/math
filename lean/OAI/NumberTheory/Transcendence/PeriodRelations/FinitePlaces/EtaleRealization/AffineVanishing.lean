module

public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz

/-!
# Affine vanishing for finite coefficients

Variant of `OAI.NumberTheory.Transcendence.WeakLefschetz.Affine` for finite coefficients.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

class BettiVanishing : Prop where
  van {k : Type} [Field k] (s : k →+* ℂ)
    (X : SchFT k) [Smooth X.π] [IsAffine X.X]
    (i : ℤ) (hi : ∀ x, (X.π.rdim x : ℤ) < i)
    (A : Type) [AddCommGroup A] [Finite A] :
    Subsingleton (Betti.cohom A (X.pt (Sp.pt s)) i)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
