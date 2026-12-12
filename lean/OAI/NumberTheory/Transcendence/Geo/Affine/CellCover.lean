module

public import OAI.NumberTheory.Transcendence.Geo.Affine.CellLow
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Sub
public import OAI.NumberTheory.Transcendence.Geo.Affine.Low

/-! # Cell cohomology via closed affine pairs

Intermediate assembly specs for the reduction to top affine cohomology.
`CellCover` describes exactly how a Cell cohomology is realized as
a subquotient of (a finite sum of) closed affine pair cohomologies.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine
open Cell


local notation "pull'[" s "]" => Cell.pullS (SFT.anFunctor (Sp.pt s)) ℚ

/-- Thin image terms of a map of cells give vanishing of pullback.
The factorization hypothesis is convenient for linear combinations. -/
def ThinPull : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ) (n : ℤ)
    {D A : Cell (SchFT K)} (f : D ⟶ A),
    (∀ i, Smooth (D.X i).π) → (∀ i, IsAffine (D.X i).X) →
    (∀ i, Smooth (A.X i).π) → (∀ i, IsAffine (A.X i).X) →
    (∀ i j, ∃ (B : SchFT K) (u : D.X i ⟶ℤ B) (v : B ⟶ A.X j),
      f.f i j = ZArrow.comp u (FreeAbelianGroup.of v) ∧
      (A.X j).X.Low (Set.range v.hom) (n - A.deg j - 1)) →
    pull'[s] n f = 0

/-- A low-dimensional support detects cohomology in any given degree,
with the same degree bound on dimension (adjusted by cell degrees). -/
def Detection : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ)
    (A : Cell (SchFT K)) (n : ℤ),
    ∃ (t : ∀ i, Set (A.X i).X), (∀ i, (A.X i).X.Low (t i) (n - A.deg i)) ∧
      ∀ X : A.Subcell, (∀ i, IsClosedImmersion (X.f i).hom) →
        (∀ i, t i ⊆ Set.range (X.f i).hom) → Function.Injective (pull'[s] n X.incl)

/-- For a cell `Z` we find an affine cell `X` mapping to it and a closed
subcell `Y` of `X`, with

* pullback `Z` to `X` injective in degree `n` and vanishing above,
* pullback `Z` to `Y` vanishing also in degree `n`, and
* the differential of `X` landing in `Y`.

This data presents degree-`n` cohomology of `Z` as a subquotient of a
finite sum of closed affine pair cohomologies: it's inside the image
in `X` of the relative cohomology of (X,Y), which splits as a sum
over terms by the last condition. -/
def CellCover : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ)
    (Z : Cell (SchFT K)) (n : ℤ),
    ∃ (X : Cell (SchFT K)) (f : X ⟶ Z) (Y : X.Subcell),
      (∀ i, IsAffine (X.X i).X) ∧ (∀ i, IsClosedImmersion (Y.f i).hom) ∧
      Function.Injective (pull'[s] n f) ∧ (∀ m > n, pull'[s] m f = 0) ∧
      pull'[s] n (Y.incl ≫ f) = 0 ∧ Y.Catches

end OAI.NumberTheory.Transcendence.TopAffine
