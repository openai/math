module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Tangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Tangent gap is a point specialization gap
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

class EvalGapKit : Prop where
  point_spGap {R : Arith} {v : R.Place}
      (e : v.Eval) (s : Specialization v) [s.Good]
      {A : R.Bundle} {Y Z : A.Cut} :
    A.Visible Y → A.Visible Z →
    e.point.spGap A Y Z = e.tanGap s A Y Z

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

export FundamentalCurve.EvalGapKit (point_spGap)

theorem point_spDist {R : Arith} {v : R.Place} [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit]
    (e : v.Eval) (s : Specialization v) [s.Good]
    {A : R.Bundle} {Y Z : A.Cut} (hy : A.Visible Y) (hz : A.Visible Z) :
    e.point.spDist A Y Z = e.tanDist s A Y Z :=
  congrArg₂ _ (e.point_spGap s hy hz) (e.point_spGap s hz hy)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
