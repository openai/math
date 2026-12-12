module

public import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedInequality
public import OAI.NumberTheory.Vojta.Geometry.Numerical.GeometricThreshold

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint

attribute [local instance] IsProjective.isProper

/-- Height on the geometric open. -/
def HeightBoundOnOpen : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} (π : X ⟶ Sp K)
    [IsProjective π] [GeometricallyIntegral π] (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral π D)
    (H : X.Line) (_ : H.IsAmple)
    (M : ReductionModel π) (r : ℕ) (_ : 1 ≤ r)
    (c : ℝ) (_ : 0 < c) (_ : c < tau π D H)
    (h_H : AlgPoint π (AlgebraicClosure K) → ℝ) (_ : IsWeilHeight H h_H),
    ∃ C : ℝ, ∀ x : AlgPoint π (AlgebraicClosure K),
      x.support ∉ exceptional π D → Module.finrank K x.field ≤ r →
      c * h_H x ≤ logDiscr x.field + M.count D x.desc + C

end OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint
