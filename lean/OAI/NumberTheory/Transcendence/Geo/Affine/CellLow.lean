module

public import OAI.NumberTheory.Transcendence.Lefschetz.HB
public import OAI.NumberTheory.Transcendence.Lefschetz.HS
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Low test lemma (spec)

For a complex of varieties and a given cohomological degree, one
can test by a complex of smooth affines which detects cohomology
in that degree but on which pullback in all higher degrees vanishes.
Assembly node.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

/-- Low test lemma. -/
def CellLow : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (s : K →+* ℂ)
    (X : Cell (SchFT K)) (n : ℤ),
  ∃ (A : Cell (SchFT K)) (f : A ⟶ X),
    (∀ i, Smooth (A.X i).π) ∧ (∀ i, IsAffine (A.X i).X) ∧
    Function.Injective (Cell.pullS (SFT.anFunctor (Sp.pt s)) ℚ n f) ∧
    ∀ m > n, Cell.pullS (SFT.anFunctor (Sp.pt s)) ℚ m f = 0

end OAI.NumberTheory.Transcendence.TopAffine
