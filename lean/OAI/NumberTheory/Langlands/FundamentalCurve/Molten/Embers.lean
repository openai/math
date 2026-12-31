module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ArithEvalGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

/-!
# Pass or fail of contact under reversal

Compare `ArithmeticIntersections.Arith.Polar`; here we calculate contact itself (in two extreme
cases)
rather than a mark trace, so we can work just with specialization.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections Arith
open scoped Ac

theorem embers [EvalRank] {R S : Arith} {v : R.Place} {w : S.Place}
    {r : Reversal R S} (h : r.Reflects v w) (s : Specialization v) [s.Good]
    {d : ℝ} (hd : 0 < d) {A : R.Bundle} (X Y : A.Cut)
    {x} (hx : 0 < x) (hX : R.rank X.obj = x) (e : w.Eval) :
    let m := v.len (s.sp 0 d A X ⊓ s.sp 0 d A Y).obj
    let sp := (h.spec s).sp (-d) 0 (r.bundle A)
    let c := e.gap ⊤ (sp (r.cut X) ⊔ sp (r.cut Y))
    (m ≤ 0 → c = 0) ∧ (d * x ≤ m → 0 < c) := by
  dsimp only
  rw [← h.windowCut_sp s (zero_add _) (add_neg_cancel _),
    ← h.windowCut_sp s (zero_add _) (add_neg_cancel _), ← h.windowCut_inf]
  constructor
  · intro hm
    have hem : s.sp 0 d A X ⊓ s.sp 0 d A Y = ⊥ := by
      symm
      apply eq_of_le_of_rk_ge bot_le
      rw [rk_sb_bot]
      change R.deg _ ≤ _
      rw [← v.weight_mul_len]
      exact mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le hm
    rw [hem,h.windowCut_bot]
    exact e.gap_of_le le_rfl
  · intro hm
    have hem : s.sp 0 d A X ⊓ s.sp 0 d A Y = s.sp 0 d A X := by
      apply eq_of_le_of_rk_ge inf_le_left
      change R.deg _ ≤ R.deg _
      rw [← v.weight_mul_len, ← v.weight_mul_len,
        s.len_sp, width, sub_zero, max_eq_left hd.le, hX]
      exact mul_le_mul_of_nonneg_left hm v.weight_pos.le
    rw [hem,h.windowCut_sp, Place.Eval.gap, top_inf_eq, e.len_sp,
      ← e.subrank_apply (w.isLocal_reduce ..) ⊤, e.subrank_top, e.isState.reduce,
      r.rank_bundle, r.rank_cut, hX, width, zero_sub, neg_neg, max_eq_left hd.le]
    change 0 < A.rank * d - d * (A.rank - x)
    rw [mul_sub,mul_comm A.rank d, sub_sub_cancel]
    exact mul_pos hd hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
