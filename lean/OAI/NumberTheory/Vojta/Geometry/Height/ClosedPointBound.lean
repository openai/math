module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.Height.WeilHeight
public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

def ClosedPointTruncatedBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsIntegral X] [Smooth π] [IsProper π]
    (D : Set X) (_ : NC π D) (M : ReductionModel π)
    (A : X.Line) (_ : Big A)
    (hK hA : X → ℝ) (_ : IsWeil (logCanonical π D) hK) (_ : IsWeil A hA)
    (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ D ⊆ Z ∧
      ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F]
        (x : X.pt F) [Mono x.hom],
        x.support ∉ Z → Module.finrank ℚ F ≤ r * Module.finrank ℚ K →
          hK x.support ≤ logDiscr F + M.count D x + ε * hA x.support + C

end OAI.NumberTheory.Vojta.Geometry
