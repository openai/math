module

public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover

/-! # Cell Cover, any field

Specification extends the old `CellCover`, same formalism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Cell

local notation "pull'[" s "]" => Cell.pullS (SFT.anFunctor (Sp.pt s)) ℚ

/-- As in CellCover, any field. -/
def FullCover : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (s : K →+* ℂ)
    (Z : Cell (SchFT K)) (n : ℤ),
    ∃ (X : Cell (SchFT K)) (f : X ⟶ Z) (Y : X.Subcell),
      (∀ i, IsAffine (X.X i).X) ∧ (∀ i, IsClosedImmersion (Y.f i).hom) ∧
      Function.Injective (pull'[s] n f) ∧ (∀ m > n, pull'[s] m f = 0) ∧
      pull'[s] n (Y.incl ≫ f) = 0 ∧ Y.Catches

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
