module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.FieldOfDefinition
public import OAI.NumberTheory.Vojta.Geometry.Height.ModelHeight
public import OAI.NumberTheory.Vojta.Geometry.Counting.Discriminant

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

/-- Weil height on algebraic points: agrees up to bounded error with
the model formula, evaluated over K(x) at a basis vector. -/
def IsWeilHeight {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} [IsProper π]
    (L : X.Line) (h : AlgPoint π (AlgebraicClosure K) → ℝ) : Prop :=
  ∃ (m : LineModel π L) (H : HermitianMetric L) (C : ℝ),
    ∀ x, |h x - cvHeight m H x.desc 1| ≤ C

namespace AlgebraicPoint

/-- Truncated Vojta inequality. -/
def TruncatedHeightInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (π : X ⟶ Sp K)
    [Smooth π] [IsProper π] [IsIntegral X]
    (D : Set X) (_ : NC π D)
    (A : X.Line) (_ : Big A)
    (M : ReductionModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ D ⊆ Z ∧
      ∀ (h_KD h_A : AlgPoint π (AlgebraicClosure K) → ℝ),
      IsWeilHeight (logCanonical π D) h_KD → IsWeilHeight A h_A →
      ∃ C : ℝ, ∀ x : AlgPoint π (AlgebraicClosure K),
        x.support ∉ Z → Module.finrank K x.field ≤ r →
        h_KD x ≤ logDiscr x.field + M.count D x.desc + ε * h_A x + C

end AlgebraicPoint
end OAI.NumberTheory.Vojta.Geometry
