module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Beat.BeatCost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Note
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fluid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Integral.IsogenyBill
import OAI.NumberTheory.Langlands.TrailOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-! Move of a critical evaluation or a beat -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {L : T.Level} [L.WindowDepth]
  {A D : L.H.Bundle} {f : Mor A.obj D.obj}
  [B.Valid] [TotalKit B.R]

omit [L.WindowDepth] in
theorem bill_le_deg [HaveCompact] (L : T.Level) (X : L.H.C) [IsTorsion X] :
    L.transverse X ≤ L.H.deg X := by
  have e := L.isBoundedSize_sub_compactLength
  unfold compactLength at e
  rw [transverse,dite_eq_left e.toIsTorsionSize]
  exact e.le_deg X

theorem Move.of_fluid [HaveCompact] (h : A.Fluid D f) (pos : 0 < A.rank)
    {b : ℝ} (le : D.deg - A.deg ≤ b * A.rank) :
    L.Move A D 0 0 b := by
  refine ⟨pos,h.iso.iso,?_⟩
  rw [neg_zero,sub_zero]
  refine ⟨trail_of_strict h.strict.hom, trail_of_strict h.strict.inv, ?_⟩
  have hi : A.Integral D h.iso.iso.hom := A.integral_map D f
  exact (hi.debits_le L.transverse L.bill_le_deg).trans le

variable [T.Valid] [TraceKit B.R] [Spot B.R] [HaveResidual]

theorem Beat.move {a b : ℝ} {v} (h : L.Beat v a b A D f) (pos : 0 < A.rank)
    {m ε : ℝ} (lo : m - ε ≤ a) (hi : b ≤ m + ε) :
    L.Move A D (L.note v m) (L.note v ε) 0 := by
  have hb : A.Integral D h.iso.iso.hom := A.integral_map D f
  have t := trail_of_integral hb
  refine ⟨pos,h.iso.iso,
    ⟨⟨t.rat,t.wandering,?_⟩,⟨h.invRat,h.inv_wandering,?_⟩,?_⟩⟩
  · intro x
    rw [Pi.sub_apply,note,note]
    split
    · exact (EReal.coe_le_coe lo).trans (h.lower_depth _ ‹_›)
    · rw [sub_zero]; exact t.compact x
  · intro x
    rw [Pi.sub_apply,Pi.neg_apply,note,note]
    split
    · refine le_trans ?_ (h.upper_depth _ ‹_›)
      rw [← EReal.coe_neg]
      exact EReal.coe_le_coe (by linarith)
    · rename_i away
      rw [neg_zero,sub_zero,EReal.coe_zero]
      exact h.away_depth _ (HaveCompact.coprime B (Ne.symm away))
  · change L.transverse.debit A D _ + L.transverse.debit D A _ ≤ _
    rw [h.inv_debit, L.transverse.debit_zero hb,add_zero,zero_mul]
