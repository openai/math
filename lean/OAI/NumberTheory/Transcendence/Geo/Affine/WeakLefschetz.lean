module

public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-! # Weak Lefschetz (spec)

Affine vanishing; dual vanishing for proper pairs with smooth affine
complement; and a sliced version through prescribed points. Assembly nodes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.WeakLefschetz

open Betti

/-- Vanishing above dimension for smooth affines. -/
def Affine : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ)
    (X : SchFT K) [Smooth X.π] [IsAffine X.X]
    (i : ℤ), (∀ x, (X.π.rdim x : ℤ) < i) →
    Subsingleton (cohom ℚ (X.pt (Sp.pt s)) i)

/-- Vanishing below dimension for proper pairs with smooth affine complement. -/
def Compact : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ)
    {X Y U : SchFT K} [IsAffine U.X]
    (f : Y ⟶ X) (j : U ⟶ X) (d : ℕ),
    SFT.PDPair f j d → ∀ i : ℤ, i < d →
    Subsingleton (relCohom ℚ (f.an (Sp.pt s)) i)

/-- Through finitely many given rational points on a smooth affine,
a closed smooth subscheme of prescribed dimension which detects
cohomology up to that dimension. Connected version. -/
def Slice : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ)
    (X : SchFT K) [Smooth X.π] [IsAffine X.X] [PathConnectedSpace (X.pt (Sp.pt s))]
    (d : ℕ) (_ : ∀ x, X.π.rdim x = d)
    {ι : Type} [Finite ι] (p : ι → (SFT.base (Sp K) ⟶ X))
    (m : ℕ), 0 < m → m ≤ d →
    ∃ (Y : SchFT K) (f : Y ⟶ X) (q : ι → (SFT.base (Sp K) ⟶ Y)),
      IsClosedImmersion f.hom ∧ (∀ i, q i ≫ f = p i) ∧
      Smooth Y.π ∧ (∀ y, Y.π.rdim y = m) ∧ IsAffine Y.X ∧
      PathConnectedSpace (Y.pt (Sp.pt s)) ∧
      ∀ i : ℤ, i ≤ m → Function.Injective (pullH ℚ (f.an (Sp.pt s)) i)

end OAI.NumberTheory.Transcendence.WeakLefschetz
