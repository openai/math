module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Pattern

/-!
# Weights of signed profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

namespace Pattern

variable {B : Base} {T : Tower B} {J : Type} {y : J}
    (p q : Pattern T y)

theorem sub_val (i a) : (p-q).val i a = p.val i a - q.val i a := rfl

theorem val_diff (i a) : p.val i a = p.gain i a - p.loss i a := by
  rw [gain_apply,loss_apply]
  cases le_total 0 (p.val i a) with
  | inl h => rw [sup_eq_left.mpr h,sup_eq_right.mpr (neg_nonpos.mpr h),sub_zero]
  | inr h => rw [sup_eq_right.mpr h,sup_eq_left.mpr (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem integral_val (i) :
    ∫ a, p.val i a ∂kappa T.K = (p.gain i).mass - (p.loss i).mass := by
  conv_lhs => arg 2; ext a; rw [p.val_diff]
  exact integral_sub (p.gain i).integrable (p.loss i).integrable

variable [Finite J]

theorem weight_smul (r : ℝ) : (r • p).weight = r * p.weight := by
  classical
  let := Fintype.ofFinite {i // i ≠ y}
  simp [weight, finsum_eq_sum_of_fintype, integral_const_mul, Finset.mul_sum]

theorem weight_sup_iff : (p ⊔ q).weight = q.weight ↔ p.AELe q := by
  let := Fintype.ofFinite {i // i ≠ y}
  rw [eq_comm,weight,weight,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => integral_mono (q.good i).integrable
    ((p ⊔ q).good i).integrable (fun _ => le_sup_right))]
  simp only [Finset.mem_univ,true_implies]
  refine forall_congr' (fun i => ?_)
  rw [integral_eq_iff_of_ae_le (q.good i).integrable ((p ⊔ q).good i).integrable
    (.of_forall fun _ => le_sup_right)]
  exact Filter.eventually_congr (.of_forall fun _ => eq_comm.trans sup_eq_right)

end Pattern
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
