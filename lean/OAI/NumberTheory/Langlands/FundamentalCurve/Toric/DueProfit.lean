module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Due
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCharge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Lifting dues via restricted bundle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith

variable {R : Arith}

/-- Modification keeping records in U. -/
@[implicit_reducible] def restricted (v : R.Place) (T : ℝ) (A : R.Bundle) (U : wCut v T A) :
    R.Bundle :=
  (v.grow (-T) 0 A U).form.rep

namespace Period

variable {v : R.Place} {T : ℝ} [v.canSpec.Good] {A : R.Bundle}
variable (p : Period v T)
include p

lemma d_restricted (U : wCut v T A) (X : A.Cut) :
    (restricted v T A U).d X = A.d X + ↑(-gap (sp v T A X) U) := by
  change (v.grow (-T) 0 A U).form.d X = _
  rw [v.canSpec.d_grow, min_eq_left (neg_nonpos.mpr p.pos.le),
    p.one, one_mul, p.len, gap, p.rk_sp]
  congr 2
  change rk X * -T + rk (sp v T A X ⊓ U) = _
  ring


variable [Coherent R]

lemma net_restricted (U : wCut v T A) {X : A.Cut} (h : A.Rational X) (ε : ℝ) :
    (restricted v T A U).degree.net (-T * ε) X =
      ↑((rk U - due v T A U X) / 2 + (ε - 1/2) * rk (sp v T A X)) := by
  rw [Degree.net, Bundle.degree_apply, p.d_restricted, p.due_eq, h.d_eq,
    ← EReal.coe_add, ← EReal.coe_sub, EReal.toReal_coe, rdist, gap, gap,
    inf_comm U, p.rk_sp]
  congr 1
  ring

lemma net_restrict_half (U : wCut v T A) {X : A.Cut} (h : A.Rational X) :
    (restricted v T A U).degree.net (-T/2) X = ↑((rk U - due v T A U X) / 2) := by
  rw [← mul_one_div, p.net_restricted U h, sub_self, zero_mul, add_zero]

lemma due_opt (U : wCut v T A) :
    ∃ X, A.Rational X ∧ due v T A U X =
      rk U - 2 * (restricted v T A U).degree.profit (-T/2) := by
  let D := (restricted v T A U).degree
  let X := D.hn.ge (-T/2)
  have h : (restricted v T A U).degree.net (-T/2) X = ↑(D.profit (-T/2)) :=
    D.net_hn_ge _
  have r : A.Rational X :=
    (Place.Lat.rational_form_iff _).mp (Bundle.d_ne_bot.mp
      ((Degree.net_ne_bot ..).mp (h.trans_ne (EReal.coe_ne_bot _))))
  rw [p.net_restrict_half U r, EReal.coe_eq_coe_iff] at h
  exact ⟨X,r, by unfold D at h; linarith⟩


lemma dueMin_profit (n : A.Neutral) (U : wCut v T A) :
    dueMin v T A U = rk U - 2 * (restricted v T A U).degree.profit (-T/2) := by
  obtain ⟨X,rx,e⟩ := p.due_opt U
  refine le_antisymm ((p.dueMin_le n _ rx).trans_eq e) (le_dueMin U fun Y hy => ?_)
  have h := (restricted v T A U).degree.net_le_profit (-T/2) Y
  rw [p.net_restrict_half U hy, EReal.coe_le_coe_iff] at h
  linarith

lemma due_min (n : A.Neutral) (U : wCut v T A) :
    ∃ X, A.Rational X ∧ dueMin v T A U = due v T A U X := by
  obtain ⟨X,rx,e⟩ := p.due_opt U
  exact ⟨X,rx,(p.dueMin_profit n U).trans e.symm⟩

/-- Recovery lower bound, also with a more relaxed modification V ⊇ U. -/
lemma recover (n : A.Neutral) {U V : wCut v T A} (h : U ≤ V) {ε : ℝ}
    (e : 0 ≤ ε) (e' : ε ≤ 1/2) :
    ε * rk U - dueMin v T A U ≤
      (restricted v T A V).degree.profit (-T * ε) := by
  have g : ∀ X : A.Cut, (restricted v T A U).degree X ≤ (restricted v T A V).degree X := by
    intro X
    rw [Bundle.degree_apply, Bundle.degree_apply, p.d_restricted, p.d_restricted]
    exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (neg_le_neg (gap_anti_right h _)))
  refine le_trans ?_ (Degree.profit_mono _ _ g _)
  obtain ⟨X,hx,hX⟩ := p.due_min n U

  have j := (restricted v T A U).degree.net_le_profit (-T * ε) X
  rw [p.net_restricted U hx, ← hX, EReal.coe_le_coe_iff] at j
  have k : rk (sp v T A X) - rk U ≤ dueMin v T A U := by
    rw [hX, p.due_eq, rdist_eq]
    linarith [rk_mono (le_sup_right (a := U) (b := sp v T A X)),
      rk_mono (inf_le_left (a := U) (b := sp v T A X)), EReal.toReal_nonpos (n.nonpos X)]
  linarith only [j, mul_le_mul_of_nonneg_left k (sub_nonneg.mpr e'),
    mul_nonneg e (p.dueMin_nonneg n U)]

end Period
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
