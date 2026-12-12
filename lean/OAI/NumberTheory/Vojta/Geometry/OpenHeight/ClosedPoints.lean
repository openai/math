module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.GeometricThreshold
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilHeight
public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant

/-!
# Theorem B (closed point version)

`exceptional π D` is E(X,D); see `ExceptionalLocusTheorem` for its guarantees as in
the introduction. `tau π D H` is τ; `PositiveGeometricThreshold` guarantees validity (existence
of threshold as a positive real). Conventions for heights, counting functions
and points are as in `ClosedPointTruncatedBound`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

def ClosedPointOpenHeightBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [GeometricallyIntegral π] [IsProjective π] [Nontrivial X]
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral π D)
    (H : X.Line) (_ : H.IsAmple)
    (hH : X → ℝ) (_ : IsWeil H hH)
    (M : ReductionModel π)
    (r : ℕ) (_ : 1 ≤ r) (c : ℝ) (_ : 0 < c) (_ : c < tau π D H),
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F]
      (x : X.pt F) [Mono x.hom],
      x.support ∉ exceptional π D → Module.finrank ℚ F ≤ r * Module.finrank ℚ K →
        c * hH x.support ≤ logDiscr F + M.count D x + C

end OAI.NumberTheory.Vojta.Geometry
