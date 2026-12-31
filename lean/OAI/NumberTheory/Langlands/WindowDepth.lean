module

public import OAI.NumberTheory.Langlands.DisplacementEnvelope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsogenyLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpotAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Window test calculus
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


theorem DepthTest.Tensor.pull {R S : Arith} {d : S.DepthTest} (h : d.Tensor)
    (hb : d.Basic) (m : TMap R S) : (d.pull m.toAddMap).Tensor where
  tensor {A B C D f g r s} hf hg := by
    rw [DepthTest.pull_holds] at *
    have := hb.seq (hb.integral ⟨_, m.mul_inv A C⟩)
      (hb.seq (h.tensor hf hg) (hb.integral ⟨_, m.mul_hom B D⟩))
    rw [m.tg.mul_nat, IsoA.inv_hom_seq, add_zero, zero_add] at this
    exact this

namespace Place.Eval

variable {R : Arith} {v : R.Place} (e : v.Eval) [R.Spot]

theorem test_basic : e.test.Basic where
  mono h h' := (EReal.coe_le_coe_iff.mpr h').trans h
  integral hf := e.spot.strict_iff.mp (e.spot.strict_integral hf)
  seq {A B C f g r s} hf hg := by
    change ((r+s:ℝ):EReal) ≤ _
    apply le_trans _ (e.spot.depth_seq A B C f g)
    rw [EReal.coe_add]
    exact add_le_add hf hg

theorem test_tensor : e.test.Tensor where
  tensor {A B C D f g r s} hf hg := by
    have h₁ := (EReal.bot_lt_coe _).trans_le hf
    have h₂ := (EReal.bot_lt_coe _).trans_le hg

    change (_ : ℝ) ≤ e.depth _ _ _
    rw [e.spot.depth_tensor h₁.ne' h₂.ne', EReal.coe_add]
    exact add_le_add hf hg


theorem test_lower [TraceKit R] (u : R.Isogeny) (r : ℝ) :
    e.test.Lower u r ↔ e.trace u.tgt.obj r = e.trace u.loss r := by
  rcases le_or_gt r 0 with hr|hr
  · rw [e.trace_of_nonpos _ hr, e.trace_of_nonpos _ hr]
    exact iff_of_true (e.test_basic.mono (e.test_basic.integral u.integral) hr) rfl
  · change (r : EReal) ≤ e.depth _ _ _ ↔ _
    rw [← e.spot.q_eq_zero (e.spot.strict_integral u.integral) hr,
      Isogeny.hom, e.spot.q_map, reducedRank, ite_eq_left hr, div_eq_zero_iff,
      or_iff_left hr.ne', sub_eq_zero]
    rfl

theorem test_upper (u : R.Isogeny) {r : ℝ} (hr : 0 ≤ r) :
    e.test.Upper u r ↔ e.Done u.loss r := by
  change ((-r : ℝ) : EReal) ≤ e.depth _ _ _ ↔ _
  rw [EReal.coe_neg, e.spot.pole u.inv_rat hr, u.domain_inv]
  rfl

omit [R.Spot] in
theorem done_iff_trace (X r) :
    e.Done X r ↔ ∀ s, e.trace X s ≤ e.trace X r := by
  simp_rw [Done, loss, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff (e.trace_nonneg _ _)]

end Place.Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt

open ArithmeticIntersections Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    (x : L.CompactPt)

theorem done_iff_trace (X r) :
    x.Done X r ↔ ∀ s, x.trace X s ≤ x.trace X r :=
  x.eval.done_iff_trace _ r

variable [B.R.Spot]

theorem test_basic : x.test.Basic := x.eval.test_basic.pull _

theorem test_tensor : x.test.Tensor :=
  x.eval.test_tensor.pull x.eval.test_basic (L.horiz false).realize.toTMap

variable [TraceKit B.R]

theorem test_lower (u : L.H.Isogeny) (r) :
    x.test.Lower u r ↔ x.trace u.tgt.obj r = x.trace u.loss r := by
  rw [test, DepthTest.pull_lower, x.eval.test_lower,
    x.eval.trace_iso (u.mapLoss (L.horiz false).realize.toAddMap)]
  rfl

theorem test_upper (u : L.H.Isogeny) {r} (hr : 0 ≤ r) :
    x.test.Upper u r ↔ x.Done u.loss r := by
  simp_rw [test, DepthTest.pull_upper, x.eval.test_upper _ hr, x.eval.done_iff_trace,
    x.eval.trace_iso (u.mapLoss (L.horiz false).realize.toAddMap), done_iff_trace]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt
