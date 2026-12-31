module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Prices
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Basket
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Close
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Price axioms via slope filtration of a perturbed lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp Amp

namespace Desk
variable (D : Desk)

private def f (w t : ℝ) : ℝ :=
  (D.stall w).degree.profit (-(D.R*t)) / D.R


private theorem f_nonneg (w t) : 0 ≤ D.f w t :=
  div_nonneg (Degree.profit_nonneg _ _) D.pos.le

private theorem d_take (w t) :
    (D.stall w).d (D.take w t) =
      (D.f w t * D.R + -(D.R*t) * D.rk (D.take w t) : ℝ) := by
  rw [f, div_mul_cancel₀ _ D.pos.ne', EReal.coe_add, ← Degree.net_hn_ge]
  exact EReal.sub_add_cancel.symm

private theorem d_le (w t) (X : D.Cut w) :
    (D.stall w).d X ≤ (D.f w t * D.R + -(D.R*t) * D.rk X : ℝ) := by
  rw [f, div_mul_cancel₀ _ D.pos.ne', EReal.coe_add]
  exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).mp
    ((D.stall w).degree.net_le_profit _ X)

private theorem convex (w t s) :
    D.f w t - D.f w s ≤ (t-s) * D.rk (D.take w t) := by
  have h := D.d_le w s (D.take w t)
  rw [d_take, EReal.coe_le_coe_iff] at h
  apply le_of_mul_le_mul_left _ D.pos
  linarith

private theorem alive (w t) (X : D.Cut w) (hx : X ≠ ⊥)
    (h : (-(D.R*t)*D.rk X : ℝ) ≤ (D.stall w).d X) : D.take w t ≠ ⊥ := by
  intro he
  have net : 0 ≤ (D.stall w).degree.net (-(D.R*t)) X := by
    rw [Degree.net, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), zero_add]
    exact h
  have opt : (D.stall w).degree.IsOpt (-(D.R*t)) X := by
    apply le_antisymm (Degree.net_le_profit ..)
    unfold take Bundle.hn at he
    rw [← Degree.net_hn_ge, he, Degree.net_bot]
    exact net
  exact hx (bot_unique (opt.le_hn_ge.trans he.le))

variable [HaveCanSpec] [TwistAPI] [AxesAPI] {w : ℝ}

private theorem total (hw : 0 < w) : w^2/2 - w*eta ≤ D.f w w := by
  have ht : D.rk (a := w) ⊤ = w :=
    (Sb.rk_top (D.E w).gen).trans (AxesAPI.law D.r hw.le).rank
  have hp := (D.pricing hw.le).cost
  rw [Arith.Place.Lat.rank_eq, (D.translation hw.le).neutral.deg, D.plaza_weight,
    sub_zero, div_one] at hp
  have h := D.d_le w w ⊤
  rw [Bundle.d_top, EReal.coe_le_coe_iff, ht] at h
  change _ ≤ (D.stall w).deg at hp
  apply le_of_mul_le_mul_left _ D.pos
  linarith


omit [TwistAPI] in
private theorem to_T (hw : 0 ≤ w) (X : D.Cut w) :
    (D.stall w).d X ≤ (D.T w).d X := by
  have hp : (D.floorPrice w).form ≤ (D.T w).form := (D.pricing hw).upper
  rw [← Bundle.d_form (D.T w)]
  exact Form.d_mono hp X

private theorem nonpos (hw : 0 ≤ w) (t) :
    D.f w t * D.R + -(D.R*t) * D.rk (D.take w t) ≤ 0 := by
  rw [← EReal.coe_le_coe_iff, ← d_take]
  exact (D.to_T hw _).trans ((D.translation hw).neutral.nonpos _)

private theorem zero (hw : 0 < w) : D.f w 0 ≤ 0 :=
  le_of_mul_le_mul_left (by linarith [D.nonpos hw.le 0]) D.pos

omit [HaveCanSpec] [TwistAPI] [AxesAPI] in
private lemma cut_pos (X : D.Cut w) : 0 < D.rk X ↔ X ≠ ⊥ := by
  change 0 < Ranked.rk X ↔ _
  rw [← Sb.rk_bot (D.E w).gen]
  constructor
  · rintro h rfl
    exact lt_irrefl _ h
  · exact fun h => lt_of_not_ge fun le => h (eq_of_le_of_rk_ge bot_le le).symm

private theorem nonneg (hw : 0 < w) {t} (h : D.take w t ≠ ⊥) : 0 ≤ t := by
  apply le_of_mul_le_mul_right _ ((D.cut_pos _).mpr h)
  apply le_of_mul_le_mul_left _ D.pos
  linarith [D.nonpos hw.le t, mul_nonneg (D.f_nonneg w t) D.pos.le]


private theorem close_iff_T (hw : 0 ≤ w) (t ε) (X Y : D.Cut w) :
    CloseTo D.plaza t (D.T w) X Y ε ↔ CloseTo D.plaza t (D.E w) X Y ε := by
  rw [mirror_close ((D.translation hw).mirror D.away)]
  change CloseTo _ _ _ ((aid _).push _) ((aid _).push _) _ ↔ _
  rw [Mor.aid_push, Mor.aid_push]
  rfl

omit [HaveCanSpec] [TwistAPI] [AxesAPI] in
private theorem move (d) (X : D.Cut w) :
    (BT.shift (D.floorPrice w) d).form.d X = (D.stall w).d X + (D.rk X * d : ℝ) := by
  have h : ((D.stall w).shift D.plaza d).form = (BT.shift (D.floorPrice w) d).form := by
    simp only [Bundle.form_shift, stall, Form.form_rep]
    rfl
  rw [← h, Bundle.d_form, Bundle.d_shift, D.plaza_weight, one_mul]
  rfl


private theorem start : D.take D.W (4 * eta * D.W) ≠ ⊥ := by
  obtain ⟨τ,hτ,X,H⟩ := D.returns
  have rx : 0 < D.rk X := H.pos
  have low : (-(τ*D.R*D.W)*D.rk X : ℝ) ≤ (D.T D.W).d X := H.cheap
  have hw : 0 ≤ D.W := zero_le_one.trans D.W_ge
  let d := D.R * (eta * D.W + eta)
  have hd : 0 ≤ d := mul_nonneg D.pos.le
    (add_nonneg (mul_nonneg eta_pos.le hw) eta_pos.le)
  have win : D.plaza.canSpec.Wins (BT.shift (D.floorPrice D.W) d) 0 (D.J D.W (eta*D.W)) := by
    have := ((D.pricing hw).wins _ (mul_nonneg eta_pos.le hw)).shift d
    rwa [neg_add_cancel] at this
  have cut := win.strip_le ((D.pricing hw).lower.trans (le_shift _ hd))
  have k := (close_cost (A := D.T D.W) (mul_nonneg D.pos.le hw) X (D.J D.W (eta*D.W)) H.rational).mp
    ((D.close_iff_T hw _ _ _ _).mpr H.close)
  have h := (add_le_add low le_rfl).trans (k.trans (Form.d_mono cut X))
  rw [move, D.plaza_weight, one_mul, ← EReal.coe_add, ← EReal.sub_le_iff_le_add
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), ← EReal.coe_sub] at h
  apply D.alive _ _ X ((D.cut_pos X).mp rx)
  apply le_trans _ h
  rw [EReal.coe_le_coe_iff]
  change _ ≤ _ + -τ * (D.R*D.W) * D.rk X - _
  dsimp [d]
  linarith only [
    mul_le_mul_of_nonneg_right hτ (mul_nonneg (mul_nonneg D.pos.le hw) rx.le),
    mul_le_mul_of_nonneg_right D.W_ge (mul_nonneg (mul_nonneg D.pos.le eta_pos.le) rx.le)]


private theorem cheapBack (hw : 0 < w) {t} (ht : t ≤ beta*w) (hx : D.take w t ≠ ⊥) :
    D.Cheap w (D.take w t) := by
  have rx := (D.cut_pos _).mpr hx
  have low : (-(beta * D.R * w) * D.rk (D.take w t) : ℝ) ≤
      (D.stall w).d (D.take w t) := by
    rw [d_take, EReal.coe_le_coe_iff]
    linarith [mul_nonneg (D.f_nonneg w t) D.pos.le,
      mul_le_mul_of_nonneg_right ht (mul_nonneg D.pos.le rx.le)]
  have paid := low.trans (D.to_T hw.le _)
  have qr := Bundle.d_ne_bot.mp (((bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)).trans_le paid).ne')
  refine ⟨qr, rx, paid, (D.close_iff_T hw.le _ _ _ _).mp ?_⟩
  let u := 1/10^8 * w
  let s := 1/10^13 * D.R * w
  have := D.pos
  have clip : D.floorPrice w ≤ D.plaza.canSpec.strip (-s) 0 (D.T w) (D.J w u) := by
    apply ((D.pricing hw.le).clip u (by unfold u; positivity)).trans
    apply D.plaza.canSpec.strip_mono_left
    dsimp [u,s]
    linarith [mul_pos D.pos hw]
  apply (close_cost (by positivity) _ _ qr).mpr
  apply le_trans _ (low.trans (Form.d_mono clip _))
  apply (add_le_add ((D.translation hw.le).neutral.nonpos _) le_rfl).trans
  rw [zero_add, D.plaza_weight, one_mul, EReal.coe_le_coe_iff]
  unfold beta rk
  exact le_of_eq (by ring)


omit [HaveCanSpec] in
private theorem cheap_ht (hw : 0 ≤ w) (X : D.Cut w) (h : D.Cheap w X)
    (C : ℝ) (hc : beta * D.R + (D.high 1).deg ≤ C) :
    (D.E w).Rational X ∧ -(w * C * D.rk X) ≤ D.ht w X := by
  have hp := (D.upper hw).d_push X
  rw [Mor.aid_push, Mor.ker_aid, inf_bot_eq, Bundle.d_bot, add_zero, D.high_deg hw] at hp
  have low := h.cheap.trans hp
  have qr := (D.upper hw).rational_push h.rational
  rw [Mor.aid_push] at qr
  refine ⟨qr, ?_⟩
  rw [← EReal.coe_toReal ((D.E w).d_ne_top X) (Bundle.d_ne_bot.mpr qr), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at low
  change -(beta * D.R * w) * D.rk X ≤ D.ht w X + _ * D.rk X at low
  linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hw (show 0 ≤ D.rk X from h.pos.le))]

private theorem getPrices [RawAPI] : Nonempty D.Prices := by
  refine ⟨⟨D.take, fun hw => D.nonneg hw, D.start,
    max 0 (beta * D.R + (D.high 1).deg), le_max_left _ _, ?_,
    D.f, D.total, D.zero, fun _ => D.convex _, D.diagonal_take⟩⟩
  intro w t hw ht hx
  have h := D.cheapBack hw ht hx
  exact ⟨h, D.cheap_ht hw.le _ h _ (le_max_right _ _)⟩

end Desk

theorem pricesProof [HaveCanSpec] [TwistAPI] [AxesAPI] [RawAPI] : PricesAPI where
  get D := Desk.getPrices D


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
