module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Desk.Pricing
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Check
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor

/-!
# Diagonal transfer of slope baskets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp Amp

private theorem basket {R : Arith} [Compatible R] (A B C D : R.Bundle)
    {T : R.Twist} {s t u v : ℝ} {f : Mor (A.tensor B).gen (C.tensor D).gen}
    (h : (A.tensor B).Budget (C.tensor D) f T)
    (hst : u + v < s + t - T.deg) (hv : D.hn.ge v = ⊥) :
    f.push ((A.hn.ge s).tensor (B.hn.ge t)) ≤ (C.hn.ge u).tensor ⊤ := by
  have hx : (A.hn.ge s).tensor (B.hn.ge t) ≤ (A.tensor B).hn.ge (s+t) := by
    rw [Bundle.hn_tensor, ← Sb.rect_eq_tensor]
    exact IndepPair.rect_le_ge_tensor _ _ _ _ _
  apply (f.push_mono hx).trans
  apply (h.hn (s+t)).trans
  apply (Score.ge_le_gt _ hst).trans
  rw [Bundle.hn_tensor, Score.tensor, IndepPair.gt_tensor]
  refine iSup₂_le fun a b => iSup_le fun hab => ?_
  rw [Sb.rect_eq_tensor]
  rcases le_total u a with hu|hu
  · exact Sb.tensor_mono (C.hn.ge_antitone hu) le_top
  · have hb : v ≤ b := by linarith
    rw [show D.hn.ge b = ⊥ from bot_unique ((D.hn.ge_antitone hb).trans hv.le), Sb.tensor_bot]
    exact bot_le


namespace Desk
variable (D : Desk)

def take (w t : ℝ) : D.Cut w := (D.stall w).hn.ge (-(D.R*t))

lemma plaza_weight : D.plaza.weight = 1 := D.B.weight_prime _

variable [TwistAPI] [AxesAPI] [RawAPI] {a b s t e u v : ℝ}

private theorem diagonal_budget (he : 0 ≤ e) (ha : e ≤ a) (hb : e ≤ b) :
    ((D.T a).tensor (D.T b)).Budget ((D.T (a-e)).tensor (D.T (b-e)))
      (D.diagonal a b e) ((roof D.B).twist e + D.toll e) := by
  have h : Paid (brM (R := (⊥ : LField)) D.s a b (a-e) (b-e) 1 e) (archFee e) :=
    paid_br 1 he
  exact ((D.traced (he.trans ha)).tensor (D.traced (he.trans hb))).budget
    ((D.traced (sub_nonneg.mpr ha)).tensor (D.traced (sub_nonneg.mpr hb)))
    (d := D.fee e) h.adm (h.arch D.r _ _) (fun _ => diag_reach he _)


theorem diagonal_take [HaveCanSpec] (he : 1/8 ≤ e) (ha : e < a) (hb : e < b)
    (hst : s + t - (1 - 40 * eta) * e < u + v) (hv : D.take (b-e) v = ⊥) :
    (D.diagonal a b e).push ((D.take a s).tensor (D.take b t)) ≤ (D.take (a-e) u).tensor ⊤ := by
  have he0 : 0 ≤ e := by linarith
  apply basket _ _ _ _ (D.step_budget he0 ha.le hb.le (D.diagonal_budget he0 ha.le hb.le)) _ hv
  rw [Twist.deg_add, Twist.deg_add, Arith.Place.deg_twist, Arith.Place.deg_twist,
    D.toll_free, D.plaza_weight, show (roof D.B).weight = 1 from D.B.weight_rat_place _]
  have big : 1 ≤ D.R * eta := (div_le_iff₀ eta_pos).mp (by simpa using D.big)
  linarith only [mul_lt_mul_of_pos_left hst D.pos, mul_le_mul_of_nonneg_right big he0,
    mul_le_mul_of_nonneg_left (show 3 ≤ 39*e by linarith) (zero_le_one.trans big)]

end Desk


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
