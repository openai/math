module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.K.ArithmeticDefs


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups Deep

/-- Identification with the filtered union (systems over number fields,
under finite base extension).
Objects and morphisms; the compatibility with tensor operations is direct.
`dR` maps are determined by Betti maps, so morphisms are specified by
their Betti matrices alone. Hom criterion given for two systems over a
common base (can always get such by base change). -/
structure LiftScope : Prop where
  objects {n : Type} [DecidableEq n] [Fintype n] (X : HSys n) :
    HGeometric X ↔ ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F)
      (Y : Sys F n), Geometric comparisonPP F Y ∧ Y.restrict qbar RI.hod = X
  hom {F : IntermediateField ℚ ℂ} [NumberField F] {n m : Type}
    [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : Sys F n} (hx : Geometric comparisonPP F X)
    {Y : Sys F m} (hy : Geometric comparisonPP F Y) (f : Matrix m n ℂ) :
    (X.restrict qbar RI.hod).IsHom (Y.restrict qbar RI.hod) f ↔
      ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : F ≤ L),
        (X.base h).IsHom (Y.base h) f
  injective {F : IntermediateField ℚ ℂ} [NumberField F]
    {n : Type} [DecidableEq n] [Fintype n]
    {X Y : Sys F n} (hx : Geometric comparisonPP F X) (hy : Geometric comparisonPP F Y) :
    X.restrict qbar RI.hod = Y.restrict qbar RI.hod → X = Y

end OAI.NumberTheory.Transcendence.MumfordTate.K
