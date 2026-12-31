module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox.Atom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLoss
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-!
# Mask alignment and jet approximation at low box
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L} {A : R.Bundle}
variable (e : LowBox L) (t : Tape P L) (w : ℝ) (i : PIndex P)


variable [(P.spec i.2.1).Good]

/-- The mask condition upstairs follows from unamplified alignment of
one high mask with the chosen low mask at the prime evaluation. -/
theorem mask_cost (D : (e.hi t w).Cut) (Y : (e.lo t w i).Cut)
    (al : i.2.evaluation.gap ((e.arrow t w i).push (P.spDepth i.2.1 e.d _ D))
      (P.spDepth i.2.1 e.d _ Y) = 0)
    (x : Probe A) :
    e.Cost t w i Y ((tLeft A.gen).sub D) x 0 := by
  rw [Cost, PPoint.scaledGap]
  apply div_nonpos_of_nonpos_of_nonneg _ (deltaPrime_positive _).le
  rw [lift, thru]
  apply le_trans (i.2.evaluation.gap_mono (Place.isLocal_reduce ..) le_rfl le_sup_left)
  rw [← Sb.top_tensor, PrimePlaces.spDepth, PrimePlaces.sp, Specialization.sp_rgt]
  have eq : e.arrow (t.amplify A) w i =
    (P.place i.2.1).rgtMap A _ _ (e.arrow t w i) := rfl
  unfold PrimePlaces.spDepth PrimePlaces.sp at al ⊢
  rw [eq, Place.rgtMap_push, Place.Eval.gap_rgt, al, mul_zero]

variable [EvalRank]

/-- The low-slot generic estimate suffices for an active leaf, if
the amplified crossing preserves that leaf's unmasked feature. -/
theorem active (Y : (e.lo t w i).Cut)
    (Z : (A.tensor (e.hi t w)).Cut) (Z' : (A.tensor (e.lo t w i)).Cut)
    (X : ℝ → A.Cut) (k ε)
    (le : e.thru t w i Z ≤ P.spDepth i.2.1 e.d _ Z')
    (approx : gap Z' ((tRight (e.lo t w i).gen).sub (X i.1) ⊔ (tLeft A.gen).sub Y)
      ≤ k * ε) :
    e.Cost t w i Y Z (.cut X) (k * (e.d * ε)) := by
  rw [Cost, PPoint.scaledGap, div_le_iff₀ (deltaPrime_positive _)]
  apply le_trans (i.2.evaluation.gap_mono (Place.isLocal_reduce ..) le le_rfl)
  rw [lift, Probe.rep, sup_comm]
  unfold PrimePlaces.spDepth PrimePlaces.sp
  rw [← Specialization.sp_rgt, ← Specialization.sp_lft, ← Specialization.sp_cross,
    Sb.top_tensor, Sb.tensor_top]
  apply le_trans (i.2.evaluation.sp_eval_gap_le ..)
  rw [depth_width, max_eq_left e.nonneg]
  apply le_trans (mul_le_mul_of_nonneg_left approx
    (mul_nonneg e.nonneg (deltaPrime_positive _).le))
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox
