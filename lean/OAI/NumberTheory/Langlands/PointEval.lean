module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.Generic

/-!
# Evaluation point

`e.point` at `e : v.Eval`, point of the spectrum whose coordinates are the
initial evaluation slopes there (Paper 2 fc:orb:local).

Use `[EvalPointKit R]` and `e.point_apply` for correctness.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open FundamentalCurve

variable {R : Arith} {v : Place R}

/-- Evaluation point. (Totalized to generic.) -/
def point (e : v.Eval) : Point R :=
  open Classical in
  if h : ∃ x : Point R, ∀ X, x X = e.slope X 0 then h.choose else Point.generic R

theorem point_apply_of_exists (e : v.Eval) (h : ∃ x : Point R, ∀ X, x X = e.slope X 0) (X : R.C) :
    e.point X = e.slope X 0 := by
  rw [point, dite_eq_left h]
  exact h.choose_spec X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

class EvalPointKit (R : Arith) : Prop where
  point_apply {v : Place R} (e : v.Eval) (X : R.C) : e.point X = e.slope X 0

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
export FundamentalCurve.EvalPointKit (point_apply)
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
