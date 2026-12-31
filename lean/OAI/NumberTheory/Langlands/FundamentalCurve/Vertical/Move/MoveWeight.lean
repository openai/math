module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move

/-!
# Scaling of profile mass
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} {T : Tower B} {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

theorem Move.weight_pat (m : Move T x y) (p : Pattern T x) :
    (m.pat p).weight = m.factor * p.weight := by
  let := Fintype.ofFinite {i // i ≠ x}
  let := Fintype.ofFinite {j // j ≠ y}
  rw [Pattern.weight,Pattern.weight,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    Finset.mul_sum]
  symm
  refine Fintype.sum_of_injective m.diag m.diag.injective _ _ ?_ ?_
  · intro j hj
    simp [m.pat_off _ hj]
  · intro i
    simp_rw [m.pat_diag]
    rw [integral_const_mul,integral_mul_left_eq_self (fun a => p.val i (a * (m.shift i)⁻¹)),
      integral_mul_right_eq_self]
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
