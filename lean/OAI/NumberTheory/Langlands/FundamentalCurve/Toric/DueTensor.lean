module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DueSort
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DueProfit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ProfitTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Tensor invariance of dues
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

variable {R : Arith}

lemma restricted_rgt (v : R.Place) (T : ℝ) (A B : R.Bundle) (U : wCut v T B) :
    (restricted v T (A.tensor B) (v.rgt (-T) 0 A B U)).form =
      (A.tensor (restricted v T B U)).form := by
  unfold restricted
  rw [← Bundle.tensor_form, Form.form_rep, Form.form_rep]
  rw [show v.grow (-T) 0 (A.tensor B) (v.rgt (-T) 0 A B U) =
    (0 : v.Lat A).tensor (v.grow (-T) 0 B U) from
      (v.zero_tensor_grow (-T) 0 A B U).symm]
  rfl


lemma restricted_degree [Coherent R] (v : R.Place) (T : ℝ)
    (A B : R.Bundle) (U : wCut v T B) :
    (restricted v T (A.tensor B) (v.rgt (-T) 0 A B U)).degree =
      (A.tensor (restricted v T B U)).degree := by
  refine Degree.ext fun X => ?_
  rw [Bundle.degree_apply, Bundle.degree_apply, ← Bundle.d_form, restricted_rgt, Bundle.d_form]

namespace Period

variable [Compatible R] {A B : R.Bundle} {v : R.Place} {T : ℝ} [v.canSpec.Good]
variable (p : Period v T)
include p

lemma dueMin_rgt (a : A.Neutral) (b : B.Neutral) (U : wCut v T B) :
    dueMin v T (A.tensor B) (v.rgt (-T) 0 A B U) = A.rank * dueMin v T B U := by
  rw [p.dueMin_profit (a.tensor b), p.dueMin_profit b, v.rk_rgt, restricted_degree,
    a.profit_tensor_left]
  ring

lemma dueMin_lft [Excess R] (a : A.Neutral) (b : B.Neutral) (U : wCut v T A) :
    dueMin v T (A.tensor B) (v.lft (-T) 0 A B U) = B.rank * dueMin v T A U := by
  rw [← p.dueMin_iso (a.tensor b) (b.tensor a) (tBraid _ _), v.braid_lft, p.dueMin_rgt b a]

end Period
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
